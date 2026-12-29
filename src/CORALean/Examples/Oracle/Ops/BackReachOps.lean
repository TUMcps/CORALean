import CORALean.ContDynamics.LinearSys.Operations.BackReachPointFloat
import CORALean.Examples.Oracle.Ops.NonlinearSysOps

/-!
# The outer backward set of a linear system at the end time

`linearSys.backReachRows` is `LinearSys.backReachRowsFloat`, the rows after the steps;
`linearSys.backReachPoint` is `LinearSys.backReachPointFloat`, the halfspaces of the set for a point
and a box of it, which `nonlinearSys.innerBoxHeld` proves. Used by `Ops/ClassOps`.

## Inputs
* none

## Output
* `handleBackReachOp` runs one of the two ops
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrix `key` of the request with `r` rows and `c` columns. -/
private def aux_matrix (dops : DtypeOps 𝕋) (req : Json) (key : String) (r c : Nat) :
    Except String (Mat 𝕋 r c) := do
  let ⟨rows, X⟩ ← parseMatColsFixed dops.readExact c (← field req key)
  if h : rows = r then pure (h ▸ X) else throw s!"`{key}` has {rows} rows, expected {r}"

/-- The generators `key` of the request with `r` rows. -/
private def aux_generators (dops : DtypeOps 𝕋) (req : Json) (key : String) (r : Nat) :
    Except String (Σ p : Nat, Mat 𝕋 r p) := do
  let ⟨rows, p, X⟩ ← parseMatDyn dops.readExact (← field req key)
  if h : rows = r then pure ⟨p, h ▸ X⟩ else throw s!"`{key}` has {rows} rows, expected {r}"

/-- The fields that both ops share. -/
private def aux_fields : List String :=
  ["A", "M", "T", "timeStep", "steps", "C", "d", "B", "cu", "Gu", "E", "cw", "Gw"]

/-- The system, the target and the sets of the request: the target, and the rows after the steps. -/
private def aux_rows (dops : DtypeOps 𝕋) (req : Json) :
    Except String (Σ n k : Nat, Option (LinearSys.BackReachRows 𝕋 k n)) := do
  -- the target and the sets of the input and the disturbance
  let ⟨k, n, C⟩ ← parseMatDyn dops.readExact (← field req "C")
  let d ← parseVecFixed dops.readExact k (← field req "d")
  let ⟨m, cu⟩ ← parseVecDyn dops.readExact (← field req "cu")
  let ⟨r, cw⟩ ← parseVecDyn dops.readExact (← field req "cw")
  let ⟨_, Gu⟩ ← aux_generators dops req "Gu" m
  let ⟨_, Gw⟩ ← aux_generators dops req "Gw" r
  pure ⟨n, k, LinearSys.backReachRowsFloat (← aux_matrix dops req "A" n n)
    (← aux_matrix dops req "M" n n) (← aux_matrix dops req "T" n n)
    (← dops.readExact "timeStep" (← scalarField req "timeStep")) (← natField req "steps") C d
    (← aux_matrix dops req "B" n m) cu Gu (← aux_matrix dops req "E" n r) cw Gw⟩

/-- `linearSys.backReachRows`. -/
private def aux_backReachRows (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "backReachRows" req aux_fields
  match ← aux_rows dops req with
  | ⟨_, _, none⟩ => pure [("offset", Json.null)]
  | ⟨_, _, some s⟩ =>
    if !noNaN (𝕋 := 𝕋) (s.offset, s.spread) then throw "backReachRows: a float is NaN"
    else pure [("normal", printMat dops.showExact s.normal),
      ("spread", printVec dops.showExact s.spread), ("offset", printVec dops.showExact s.offset)]

/-- `linearSys.backReachPoint`. -/
private def aux_backReachPoint (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "backReachPoint" req (aux_fields ++ ["z", "Y"])
  -- the target, the point and the box
  let ⟨n, z⟩ ← parseVecDyn dops.readExact (← field req "z")
  let ⟨k, C⟩ ← parseMatColsFixed dops.readExact n (← field req "C")
  let d ← parseVecFixed dops.readExact k (← field req "d")
  let Y ← parseIntervalVecFixed dops.readExact n (← field req "Y")
  -- the sets of the input and the disturbance
  let ⟨m, cu⟩ ← parseVecDyn dops.readExact (← field req "cu")
  let ⟨r, cw⟩ ← parseVecDyn dops.readExact (← field req "cw")
  let ⟨_, Gu⟩ ← aux_generators dops req "Gu" m
  let ⟨_, Gw⟩ ← aux_generators dops req "Gw" r
  match LinearSys.backReachPointFloat (← aux_matrix dops req "A" n n)
      (← aux_matrix dops req "M" n n) (← aux_matrix dops req "T" n n)
      (← dops.readExact "timeStep" (← scalarField req "timeStep")) (← natField req "steps") C d
      (← aux_matrix dops req "B" n m) cu Gu (← aux_matrix dops req "E" n r) cw Gw z Y with
  | none => pure [("offset", Json.null)]
  | some (N, o) =>
    if !noNaN (𝕋 := 𝕋) o then throw "backReachPoint: a float is NaN"
    else pure [("normal", printMat dops.showExact N), ("offset", printVec dops.showExact o)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every op of this file, with its class. -/
def backReachOpNames : List String := ["linearSys.backReachPoint", "linearSys.backReachRows"]

/-- `linearSys.<name>`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleBackReachOp (dops : DtypeOps 𝕋) (name : String) (req : Json) : Option Resp :=
  match name with
  | "backReachPoint" => some (aux_backReachPoint dops req)
  | "backReachRows" => some (aux_backReachRows dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
