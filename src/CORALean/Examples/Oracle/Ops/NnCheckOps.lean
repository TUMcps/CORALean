import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.NN.Operations.BufferStore
import CORALean.NN.Operations.BufferVisual
import CORALean.NN.Operations.CheckAdamStep
import CORALean.NN.Operations.CheckClose
import CORALean.NN.Operations.CheckSgdStep
import CORALean.NN.Operations.CheckWeightBound

/-!
# The checks of the optimizers' steps

CORA.cpp steps the parameters with libtorch's SGD and Adam; the oracle checks the new values
against the step over ℚ. The entries of all parameters stand in one list.

## Inputs
* `dops` – dtype operations
* `op` – operation name
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The finite scalars of the list in field `name`. -/
private def aux_values (dops : DtypeOps 𝕋) (req : Json) (name : String) :
    Except String (Array ℚ) := do
  let _ ← field req name
  if !finiteFields req [name] then throw s!"`{name}`: an exact check needs finite values"
  pure ((← readFloatScalars dops req name).map ToRat.toRat)

/-- The list of `n` scalars in field `name`. -/
private def aux_entries (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : ℕ) :
    Except String (Fin n → ℚ) := do
  let a ← aux_values dops req name
  if a.size ≠ n then throw s!"`{name}` has {a.size} entries, expected {n}"
  pure fun i => a.getD i 0

/-- The scalar in field `name`, sent as a list of one. -/
private def aux_one (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String ℚ := do
  return (← aux_entries dops req name 1) 0


/-- The rows of scalars in the list `j`. -/
private def aux_rows (dops : DtypeOps 𝕋) (name : String) (width : ℕ) (j : Json) :
    Except String (List (List 𝕋)) := do
  pure ((← readFloatRows dops (Json.mkObj [(name, j)]) name width).toList.map Array.toList)

/-- The rows on the wire, each entry exact. -/
private def aux_print (dops : DtypeOps 𝕋) (rows : List (List 𝕋)) : Json :=
  Json.arr (rows.map fun r =>
    Json.arr (r.map fun x => Json.str (dops.showExact x)).toArray).toArray


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The checks of the optimizers. -/
def handleNnCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "checkSgdStep" => some (do
    checkFields op req ["n", "tol", "lr", "mu", "lambda", "w", "g", "m", "w2", "m2"]
    let n ← natField req "n"
    let e := fun name => aux_entries dops req name n
    valueBool (NeuralNetwork.checkSgdStep (← aux_one dops req "tol") (← aux_one dops req "lr")
      (← aux_one dops req "mu") (← aux_one dops req "lambda") (← e "w") (← e "g") (← e "m")
      (← e "w2") (← e "m2")))
  -- the two moments, and the root of the second between its bounds
  | "checkAdamStep" => some (do
    checkFields op req ["n", "tol", "lr", "beta1", "beta2", "epsilon", "lambda", "t", "amsgrad",
      "w", "g", "m", "v", "vmax", "w2", "m2", "v2", "vmax2", "lo", "hi"]
    let n ← natField req "n"
    let e := fun name => aux_entries dops req name n
    let t ← natField req "t"
    if t = 0 then throw "`t` counts the steps from 1"
    valueBool (NeuralNetwork.checkAdamStep (← aux_one dops req "tol") (← aux_one dops req "lr")
      (← aux_one dops req "beta1") (← aux_one dops req "beta2") (← aux_one dops req "epsilon")
      (← aux_one dops req "lambda") t ((← natField req "amsgrad") ≠ 0) (← e "w") (← e "g")
      (← e "m") (← e "v") (← e "vmax") (← e "w2") (← e "m2") (← e "v2") (← e "vmax2")
      (← e "lo") (← e "hi")))
  -- the weights of a cast, and of Glorot's draws
  | "checkClose" => some (do
    checkFields op req ["n", "rel", "abs", "w", "w2"]
    let n ← natField req "n"
    valueBool (NeuralNetwork.checkClose (← aux_one dops req "rel") (← aux_one dops req "abs")
      (← aux_entries dops req "w" n) (← aux_entries dops req "w2" n)))
  | "checkWeightBound" => some (do
    checkFields op req ["n", "tol", "k", "w"]
    let n ← natField req "n"
    valueBool (NeuralNetwork.checkWeightBound (← aux_one dops req "tol") (← natField req "k")
      (← aux_entries dops req "w" n)))
  -- the ring of the replay buffer, and the batch at the drawn indices
  | "bufferStore" => some (do
    checkFields op req ["width", "capacity", "slots", "position", "size", "rows", "indices"]
    let width ← natField req "width"
    let capacity ← natField req "capacity"
    let slots ← aux_rows dops "slots" width (← field req "slots")
    if capacity = 0 ∨ slots.length ≠ capacity then throw "`slots`: one row per slot of the ring"
    let stored := NeuralNetwork.bufferStore capacity slots (← natField req "position")
      (← natField req "size") (← aux_rows dops "rows" width (← field req "rows"))
    let drawn ← (← natArrField req "indices").toList.mapM fun k =>
      match stored.1[k]? with
      | some r => pure r
      | none => throw s!"`indices`: {k} is past the last slot"
    pure [("slots", aux_print dops stored.1), ("position", Json.num stored.2.1),
      ("size", Json.num stored.2.2), ("batch", aux_print dops drawn)])
  -- the entries of the visual data, one per episode
  | "bufferVisual" => some (do
    checkFields op req ["width", "episodes", "data", "episode", "rows"]
    let width ← natField req "width"
    let ids ← natArrField req "episodes"
    let data ← match ← field req "data" with
      | Json.arr a => a.toList.mapM (aux_rows dops "data" width)
      | _ => throw "`data` must be a list"
    if data.length ≠ ids.size then throw "`data`: one list of rows per episode"
    let out := NeuralNetwork.bufferVisual (ids.toList.zip data) (← natField req "episode")
      (← aux_rows dops "rows" width (← field req "rows"))
    pure [("episodes", Json.arr (out.map fun e => Json.num e.1).toArray),
      ("data", Json.arr (out.map fun e => aux_print dops e.2).toArray)])
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
