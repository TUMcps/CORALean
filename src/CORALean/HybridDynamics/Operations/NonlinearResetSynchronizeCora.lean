module

public import CORALean.Global.ExprFloat
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `NonlinearReset.synchronizeCora`

CORA.cpp's `NonlinearReset::synchronize` on its expressions: post-state `i` starts as its own
variable if `i ∈ idStates` and as the constant `0` otherwise, and the expressions of the resets are
added to it one after the other through CORA.cpp's `plus` (`ExprFloat.lean`). It is the expression
form of `NonlinearReset.synchronize`.

## Inputs
* `fs` – the expressions of each reset, one per post-state
* `q` – the number of post-states
* `idStates` – states kept by identity

## Output
* the expressions of the summed reset
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def NonlinearReset.synchronizeCora (fs : List (List (ExprData 𝕋))) (q : ℕ) (idStates : List ℕ) :
    List (ExprData 𝕋) :=
  -- 1. the states that keep their values, the others 0
  let start : List (ExprData 𝕋) :=
    (List.range q).map fun i => if idStates.contains i then .var i else .const zero
  -- 2. plus every reset
  fs.foldl (fun acc r => (List.range q).map fun i =>
    ExprData.plusFloat (acc.getD i (.const zero)) (r.getD i (.const zero))) start

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
