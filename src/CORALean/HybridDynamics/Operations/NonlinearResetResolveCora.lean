module

public import CORALean.Global.ExprSubstituteFloat

@[expose] public section

/-!
# `NonlinearReset.resolveCora`

CORA.cpp's `NonlinearReset::resolve` on its expressions: the states stay, and input slot `s` (the
slots of the components one after the other) becomes variable `n + a` if it is bound to global
input `a`, or the expression of the output it is bound to, by `ExprData.substituteFloat`. The
outputs read the states only. It is the expression form of `NonlinearReset.resolve` without CORA's
feedthrough; `NonlinearReset.resolveCORA` is CORA's renumbering, which differs.

## Inputs
* `f` – the expressions of the reset
* `n` – the number of states
* `outputs` – the expressions of the outputs of each component
* `binds` – the source of every slot: `none` a global input, `some c` an output of component `c`

## Output
* the expressions of the resolved reset, or the error of the substitution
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

def NonlinearReset.resolveCora (f : List (ExprData 𝕋)) (n : ℕ)
    (outputs : List (List (ExprData 𝕋))) (binds : List (Option ℕ × ℕ)) :
    Except String (List (ExprData 𝕋)) := do
  -- 1. the states stay, each slot becomes its global input or the output it is bound to
  let slots ← binds.mapM fun (c, l) => match c with
    | none => pure (ExprData.var (n + l))
    | some c => match outputs[c]? >>= (·[l]?) with
      | some e => pure e
      | none => throw s!"resolve: output {l} of component {c} is not given"
  let values : List (ExprData 𝕋) := (List.range n).map ExprData.var ++ slots
  -- 2. the reset with the global inputs
  f.mapM (ExprData.substituteFloat values)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
