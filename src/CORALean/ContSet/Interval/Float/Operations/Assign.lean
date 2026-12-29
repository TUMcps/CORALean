module

public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# `Interval.assign`: an interval with some entries replaced

CORA's `I(indices) = values`: the entry `idx k` of the result is entry `k` of the values, every
other entry that of the argument. Of an index that stands twice the first value is taken. Stored
floats are moved, nothing is computed.

## Inputs
* `idx` – the entries to replace
* `I` – interval
* `V` – their new values

## Output
* interval with the entries replaced
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {α : Type} {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Interval.assign (idx : Fin m → Fin n) (I : Interval (Fin n → α)) (V : Interval (Fin m → α)) :
    Interval (Fin n → α) where
  inf := fun i => match (List.finRange m).find? (fun k => idx k = i) with
    | some k => V.inf k
    | none => I.inf i
  sup := fun i => match (List.finRange m).find? (fun k => idx k = i) with
    | some k => V.sup k
    | none => I.sup i

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
