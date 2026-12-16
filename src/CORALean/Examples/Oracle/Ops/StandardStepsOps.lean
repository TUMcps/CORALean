import CORALean.ContDynamics.LinearSys.Operations.StandardStepsFloat
import CORALean.ContDynamics.LinearSys.Operations.WrappingFreeStepsFloat
import CORALean.ContDynamics.LinearSys.Operations.BlockStepFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `linearSys.standardSteps`: the steps of `standard` with an input

`LinearSys.standardStepsFloat` of `X0`, from the matrix exponential `eAdt` (`e^{AΔt}`, the
backend's exponential), the correction matrix `F` (`{inf, sup}`) and the input solution of one
step (`PU`, `Pu`, `Cinput`): per step the set over the step `R` and the set at its end `tp`. At
`nearest` only: the steps are CORA.cpp's in its order.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A square matrix of the wire at the dimension `n`. -/
private def aux_square (dops : DtypeOps 𝕋) (n : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 n n) := do
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n j
  if hr : r = n then pure (hr ▸ M) else throw s!"`{name}` has {r} rows, expected {n}"

/-- A square interval matrix of the wire at the dimension `n`. -/
private def aux_squareInterval (dops : DtypeOps 𝕋) (n : Nat) (name : String) (j : Json) :
    Except String (Interval (Mat 𝕋 n n)) := do
  let ⟨r, M⟩ ← parseIntervalMatColsFixed dops.readExact n j
  if hr : r = n then pure (hr ▸ M) else throw s!"`{name}` has {r} rows, expected {n}"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.standardSteps`: `LinearSys.standardStepsFloat`, with the input solution or without
it; the sets of every step. -/
def handleStandardSteps (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "standardSteps"
  checkFields "standardSteps" req ["X0", "eAdt", "F", "PU", "Pu", "Cinput", "order", "steps"]
  let dz ← parseZonotope dops.readExact (← field req "X0")
  let n := dz.n
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n (← field req "eAdt")
  let ⟨rF, F⟩ ← parseIntervalMatColsFixed dops.readExact n (← field req "F")
  if hr : r = n then
    if hF : rF = n then
      let eAdt : Mat 𝕋 n n := hr ▸ M
      let F' : Interval (Mat 𝕋 n n) := hF ▸ F
      -- the input solution of one step, when the request has one
      let inp ← match fieldOpt req "PU" with
        | none => pure none
        | some jPU => do
          let PU ← parseZonotopeFixed dops.readExact n jPU
          let Pu ← parseVecFixed dops.readExact n (← field req "Pu")
          let Cinput ← parseZonotopeFixed dops.readExact n (← field req "Cinput")
          pure (some (PU, Pu, Cinput))
      -- the sets over the steps and at their ends
      let steps := LinearSys.standardStepsFloat dz.Z eAdt F' inp
        (← natField req "order") (← natField req "steps")
      pure [("steps", Json.arr (steps.toArray.map fun s => Json.mkObj
        [("R", printZonotope dops.showExact s.1), ("tp", printZonotope dops.showExact s.2)]))]
    else throw s!"`F` has {rF} rows, expected {n}"
  else throw s!"`eAdt` has {r} rows, expected {n}"

/-- `linearSys.wrappingFreeSteps`: `LinearSys.wrappingFreeStepsFloat`, with the input solution
(`PU`, `Pu`, `Cinput`) or without it; per step the set at its end `tp` and the set over it `R`. -/
def handleWrappingFreeSteps (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  -- the guaranteed dtypes are refused, the fields are the sets and the matrices of the step
  dops.requireUnguaranteed "wrappingFreeSteps"
  checkFields "wrappingFreeSteps" req ["X0", "eAdt", "F", "PU", "Pu", "Cinput", "steps"]
  let dz ← parseZonotope dops.readExact (← field req "X0")
  let n := dz.n
  let ⟨r, M⟩ ← parseMatColsFixed dops.readExact n (← field req "eAdt")
  let ⟨rF, F⟩ ← parseIntervalMatColsFixed dops.readExact n (← field req "F")
  if hr : r = n then
    if hF : rF = n then
      let eAdt : Mat 𝕋 n n := hr ▸ M
      let F' : Interval (Mat 𝕋 n n) := hF ▸ F
      -- the input solution of one step, when the request has one
      let inp ← match fieldOpt req "PU" with
        | none => pure none
        | some jPU => do
          let PU ← parseZonotopeFixed dops.readExact n jPU
          let Pu ← parseVecFixed dops.readExact n (← field req "Pu")
          let Cinput ← parseZonotopeFixed dops.readExact n (← field req "Cinput")
          pure (some (PU, Pu, Cinput))
      -- the sets at the ends of the steps and over them
      let steps := LinearSys.wrappingFreeStepsFloat dz.Z eAdt F' inp (← natField req "steps")
      pure [("steps", Json.arr (steps.toArray.map fun s => Json.mkObj
        [("tp", printZonotope dops.showExact s.1), ("R", printZonotope dops.showExact s.2)]))]
    else throw s!"`F` has {rF} rows, expected {n}"
  else throw s!"`eAdt` has {r} rows, expected {n}"

/-- `linearSys.blockStep`: `LinearSys.blockStepFloat`, the eight sets of one step on one block. -/
def handleBlockStep (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  -- the guaranteed dtypes are refused, the fields are the sets, the step and the matrices
  dops.requireUnguaranteed "blockStep"
  checkFields "blockStep" req ["X", "U", "u", "dt", "eAdt", "Ainv", "terms", "rem", "F", "G"]
  let dz ← parseZonotope dops.readExact (← field req "X")
  let n := dz.n
  let U ← parseZonotopeFixed dops.readExact n (← field req "U")
  let u ← parseZonotopeFixed dops.readExact n (← field req "u")
  let dt ← dops.readExact "dt" (← scalarField req "dt")
  -- the inverse of A, when A is invertible
  let Ainv ← match fieldOpt req "Ainv" with
    | none => pure none
    | some j => some <$> aux_square dops n "Ainv" j
  -- the powers of A with their weights
  let terms ← (← arrField req "terms").toList.mapM fun t => do
    pure (← aux_square dops n "A" (← field t "A"),
      ← dops.readExact "w" (← scalarField t "w"))
  let eAdt ← aux_square dops n "eAdt" (← field req "eAdt")
  let sets := LinearSys.blockStepFloat dz.Z U u dt eAdt
    Ainv terms (← aux_squareInterval dops n "rem" (← field req "rem"))
    (← aux_squareInterval dops n "F" (← field req "F"))
    (← aux_squareInterval dops n "G" (← field req "G"))
  pure [("sets", Json.arr (sets.toArray.map fun Z =>
    Json.mkObj [("Z", printZonotope dops.showExact Z)]))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
