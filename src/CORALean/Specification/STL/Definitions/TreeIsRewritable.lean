module

public import CORALean.Specification.STL.Definitions.Basic
public import CORALean.Specification.STL.Definitions.Tree
public import CORALean.Specification.STL.Operations.TreeTemporal

@[expose] public section

/-!
# The formulas in steps that the rewriting of sampled time is proven for

Every window is `[a, b]` with whole numbers `a ≤ b` of at most `N` steps, and negation stands at
predicates only.

## Inputs
* `N` – the largest number of steps

## Output
* whether the rewriting is proven for the formula
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   30-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows are whole steps, and negation stands at predicates only. -/
def STL.Tree.IsRewritable (N : ℕ) : STL.Tree 𝕋 𝕋 n → Prop
  | .tt | .ff | .cmp _ _ _ => True
  | .not φ => φ.temporal = false
  | .and φ ψ | .or φ ψ => φ.IsRewritable N ∧ ψ.IsRewritable N
  | .until a b φ ψ => STL.IsStepWindow N a b ∧ φ.IsRewritable N ∧ ψ.IsRewritable N
  | .release a b φ ψ => STL.IsStepWindow N a b ∧ φ.IsRewritable N ∧ ψ.IsRewritable N
  | .finally a b φ | .globally a b φ => STL.IsStepWindow N a b ∧ φ.IsRewritable N
  | .next _ φ => φ.IsRewritable N

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
