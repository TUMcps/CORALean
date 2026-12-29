module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSameFunction

@[expose] public section

/-!
# `DynExpr.oppositeFunction`: two trees that are `f` and `-f`

Whether one of two trees is certainly the negative of the other: their sum multiplied out has no
term, or one of them is the negation of a tree that is the same function as the other.

## Inputs
* `n` – dimension
* `m` – number of inputs
* `f` – tree
* `g` – tree

## Output
* whether they are certainly opposite
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.oppositeFunction (n m : ℕ) (f g : DynExpr 𝕋) : Bool :=
  (DynExpr.add f g).terms n m == some [] ||
  (match f with | .neg a => a.sameFunction n m g | _ => false) ||
  match g with | .neg b => f.sameFunction n m b | _ => false

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
