module

public import CORALean.Global.ExprSubstituteFloat
public import CORALean.Global.StepOf
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `NonlinearReset.liftCora`

CORA.cpp's `NonlinearReset::lift` on its expressions: the reset's variables are renamed into the
larger space (state `j` to `stateBind j`, input `j` to variable `N + inputBind j`) by
`ExprData.substituteFloat`; every post-state is its own variable if `id` holds and the constant
`0` otherwise, then the renamed expressions are written to `stateBind`, in order. It is the
expression form of `NonlinearReset.lift`.

## Inputs
* `f` – the expressions of the reset, one per state
* `N` – larger state dimension
* `stateBind` – state index map
* `inputBind` – input index map
* `id` – identity outside the bound states

## Output
* the expressions of the reset on the larger space, or the error of the substitution
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NonlinearReset.liftCora (f : List (ExprData 𝕋)) (N : ℕ) (stateBind : Fin n → Fin N)
    (inputBind : Fin m → ℕ) (id : Bool) : Except String (List (ExprData 𝕋)) := do
  -- 1. the reset on its states and inputs where they are in the large space
  let values : List (ExprData 𝕋) := (List.finRange n).map (fun j => .var (stateBind j).val) ++
    (List.finRange m).map (fun j => .var (N + inputBind j))
  let bound ← f.mapM (ExprData.substituteFloat values)
  -- 2. every state keeps its value or is 0
  let rest : List (ExprData 𝕋) := (List.range N).map fun i => if id then .var i else .const zero
  -- 3. the bound ones are f
  pure ((List.finRange n).foldl (fun acc j => match bound[j.val]? with
    | some e => acc.set (stateBind j).val e
    | none => acc) rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
