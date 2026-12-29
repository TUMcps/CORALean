module

public import CORALean.HybridDynamics.Operations.LevelSetCompactTrees

@[expose] public section

/-!
# Two level sets with the same constraints

CORA.cpp's `LevelSet::isequal` without a tolerance: both without a redundant constraint, every
constraint of the first takes the first unused one of the second with its comparison and its
function, and none is left over.

## Inputs
* `n` – dimension
* `cs` – constraints
* `ds` – constraints

## Output
* whether the sets are certainly equal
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

/-- Every constraint of the first list has one of its own in the second, and none is left. -/
@[step_of LevelSet.isequalTrees]
def LevelSet.step_matched (n : ℕ) :
    List (DynExpr 𝕋 × CompOp) → List (DynExpr 𝕋 × CompOp) → Bool
  | [], ds => ds.isEmpty
  | c :: cs, ds =>
    match ds.findIdx? fun d => c.2 = d.2 && c.1.sameFunction n 0 0 d.1 with
    | some j => step_matched n cs (ds.eraseIdx j)
    | none => false


-- =====================================  MAIN DEFINITION  ====================================== --

def LevelSet.isequalTrees (n : ℕ) (cs ds : List (DynExpr 𝕋 × CompOp)) : Bool :=
  step_matched n (compactTrees n cs) (compactTrees n ds)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
