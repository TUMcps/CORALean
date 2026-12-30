module

public import CORALean.Global.StepOf
public import CORALean.Specification.STL.Definitions.TimeAt
public import CORALean.Specification.STL.Operations.Basic
public import CORALean.Specification.STL.Operations.TreeTemporal
public import CORALean.Specification.STLInterval.Operations.Plus
public import CORALean.Specification.STLInterval.Operations.PlusNum
public import CORALean.Specification.STLInterval.Operations.StlIntervalBounds

@[expose] public section

/-!
# `STL.Tree.getTimesFloat`

CORA's `@stl/getTimes` in CORA.cpp's order: the parts that are not temporal, each with the time at
which the formula looks at it, a point or a window. `next` moves the time, an operator with a window
adds its window. Under `until` and `release` the left operand has to hold from time `0` to the
witness, so its window is `[0, b]`; CORA takes `[a, b]` there as well and so misses the times
before `a`.

## Inputs
* none

## Output
* the parts with their times, in the order of `assignIdentifiers`; `none` where CORA's interval
  constructor refuses a window below `0`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The window `I` moved by `c ≥ 0` (CORA's `I + c`); `none` below `0`. -/
@[step_of STL.Tree.getTimesFloat]
def STL.Tree.step_shiftWindow (I : STLInterval 𝕋) (c : 𝕋) : Option (STLInterval 𝕋) :=
  if hc : toReal (0 : 𝕋) ≤ toReal (addDown I.lowerBound c) then
    some (I.plusNum c (fun _ => by rwa [toReal_zero_eq] at hc))
  else none

/-- The time under an operator with the window `[a, b]`: the window plus the time. -/
@[step_of STL.Tree.getTimesFloat]
def STL.Tree.step_under (a b : 𝕋) : STL.TimeAt 𝕋 → Option (STL.TimeAt 𝕋)
  | .point t =>
    (STL.Tree.step_shiftWindow (STLInterval.stlIntervalBounds a (some b) true true) t).map .window
  | .window I => some (.window ((STLInterval.stlIntervalBounds a (some b) true true).plus I))


-- =====================================  MAIN DEFINITION  ====================================== --

def STL.Tree.getTimesFloat : STL.Tree 𝕋 𝕋 n → STL.TimeAt 𝕋 →
    Option (List (STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋))
  -- `&` and `|` pass the time to both operands, a temporal `~` to its operand
  | .and φ ψ, time =>
    if φ.temporal || ψ.temporal then do
      pure ((← φ.getTimesFloat time) ++ (← ψ.getTimesFloat time))
    else some [(.and φ ψ, time)]
  | .or φ ψ, time =>
    if φ.temporal || ψ.temporal then do
      pure ((← φ.getTimesFloat time) ++ (← ψ.getTimesFloat time))
    else some [(.or φ ψ, time)]
  | .not φ, time => if φ.temporal then φ.getTimesFloat time else some [(.not φ, time)]
  -- `next` moves the time, a point to a point and a window to a window
  | .next a φ, .point t => φ.getTimesFloat (.point (addUp a t))
  | .next a φ, .window I => do
    φ.getTimesFloat (.window (← STL.Tree.step_shiftWindow I a))
  -- the operators with a window
  | .until a b φ ψ, time => do
    let l ← φ.getTimesFloat (← STL.Tree.step_under zero b time)
    let r ← ψ.getTimesFloat (← STL.Tree.step_under a b time)
    pure (l ++ r)
  | .release a b φ ψ, time => do
    let l ← φ.getTimesFloat (← STL.Tree.step_under zero b time)
    let r ← ψ.getTimesFloat (← STL.Tree.step_under a b time)
    pure (l ++ r)
  | .finally a b φ, time => do φ.getTimesFloat (← STL.Tree.step_under a b time)
  | .globally a b φ, time => do φ.getTimesFloat (← STL.Tree.step_under a b time)
  | φ, time => some [(φ, time)]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
