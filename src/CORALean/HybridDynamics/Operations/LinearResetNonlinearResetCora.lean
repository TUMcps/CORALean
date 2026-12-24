module

public import CORALean.Global.ExprFloat
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `LinearReset.nonlinearResetCora`

CORA.cpp's `LinearReset::nonlinear_reset`: the affine reset `x ↦ A x + B u + c` as one expression
per post-state, through CORA.cpp's constructors (`ExprFloat.lean`). Component `i` starts at the
constant `c i` and adds `A i j * x_j` for every state `j`, then `B i j * u_j` for every input `j`
(variable `n + j`), skipping a weight that is `0`. `Transition.toNonlinearResetFloat` is the
interval extension of the same map.

## Inputs
* `A` – reset matrix
* `B` – input matrix
* `c` – reset offset

## Output
* the expressions of the post-states
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {q n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `e + w_j * var(offset + j)` over the weights that are not `0`, in their order. -/
@[step_of LinearReset.nonlinearResetCora]
def LinearReset.step_rowCora {len : ℕ} (e : ExprData 𝕋) (w : Fin len → 𝕋) (offset : ℕ) :
    ExprData 𝕋 :=
  (List.finRange len).foldl (fun acc j =>
    if le (w j) zero && le zero (w j) then acc
    else ExprData.plusFloat acc (ExprData.timesFloat (.const (w j)) (.var (offset + j.val)))) e


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearReset.nonlinearResetCora (A : Mat 𝕋 q n) (B : Mat 𝕋 q m) (c : Vec 𝕋 q) :
    List (ExprData 𝕋) :=
  -- each component: the offset, then the terms of the states and of the inputs
  (List.finRange q).map fun i =>
    LinearReset.step_rowCora (LinearReset.step_rowCora (.const (c i)) (A i) 0) (B i) n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
