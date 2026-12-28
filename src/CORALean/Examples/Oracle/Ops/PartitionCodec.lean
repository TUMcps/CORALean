import CORALean.DiscrDynamics.GridPartition.Definitions.GridPartitionFloat
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The partition of a request

`dividers`, one column per dimension, each of at least two increasing numbers.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the grid partition with its dimension, or an error message
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The partition cut at the request's `dividers`. -/
def parsePartition (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n : Nat, Float.GridPartition 𝕋 n) := do
  let ds ← (← arrField req "dividers").mapM fun j => do
    let ⟨k, v⟩ ← parseVecDyn dops.readExact j
    let d := Array.ofFn v
    if k < 2 then throw "partition: every dimension needs at least two dividers"
    -- a decreasing pair would cut an empty cell
    if (List.range (k - 1)).any fun i =>
        !(FloatOps.le (d.getD i FloatOps.zero) (d.getD (i + 1) FloatOps.zero)) then
      throw "partition: the dividers must increase"
    pure d
  pure ⟨ds.size, fun j => ds[j].size - 1, fun j k => ds[j].getD k FloatOps.zero⟩

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
