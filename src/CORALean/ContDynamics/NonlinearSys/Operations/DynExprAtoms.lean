module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsAtom

@[expose] public section

/-!
# The operations of an expression that are not multiplied out

The largest parts of the expression that are no polynomials of other parts, each once: the variables
that `DynExpr.terms` needs beside the states and the inputs.

## Inputs
* `n` – number of states
* `m` – number of inputs
* `f` – the expression

## Output
* the operations, in the order in which they occur
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- All of them, in their order. -/
@[step_of DynExpr.atoms]
def DynExpr.step_collect (n m : ℕ) (f : DynExpr 𝕋) : List (DynExpr 𝕋) :=
  if f.isAtom n m then [f] else
  match f with
  | .add a b | .sub a b | .mul a b => step_collect n m a ++ step_collect n m b
  | .neg a | .div a _ | .pow a _ => step_collect n m a
  | _ => []


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.atoms (n m : ℕ) (f : DynExpr 𝕋) : List (DynExpr 𝕋) :=
  (step_collect n m f).foldl (fun l a => if l.any (·.same a) then l else l ++ [a]) []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
