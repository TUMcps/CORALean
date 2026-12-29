import CORALean.ContDynamics.NonlinearSys.Operations.InnerCutFloat
import CORALean.ContDynamics.NonlinearSys.Operations.InnerErrorFloat
import CORALean.ContSet.Interval.Float.Operations.HoldsRows
import CORALean.Examples.Oracle.Ops.NonlinearSysOps

/-!
# The step of the inner reach

`nonlinearSys.innerError` is `NonlinearSys.innerErrorFloat`, `nonlinearSys.innerCut` is
`NonlinearSys.innerCutFloat` with the box of the error zonotope, and `nonlinearSys.innerBoxHeld` is
`Interval.holdsRows`, the hypotheses of `NonlinearSys.innerReachFloat_subset_reachSetExact` on the
boxes; its certificate is exact at every dtype, its solver runs best at nearest. The wire shapes are
in `experiments/oracle/README.md`.

## Inputs
* none

## Output
* `handleInnerStepOp` runs one of the three ops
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

/-- A matrix of the request with `r` rows and `n` columns. -/
private def aux_matrix (dops : DtypeOps 𝕋) (r n : Nat) (j : Json) : Except String (Mat 𝕋 r n) := do
  let ⟨rows, M⟩ ← parseMatColsFixed dops.readExact n j
  if h : rows = r then pure (h ▸ M) else throw s!"a matrix has {rows} rows, expected {r}"

/-- `nonlinearSys.innerError`. -/
private def aux_innerError (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "innerError" req ["n", "m", "f", "p", "u", "X", "abstrerr", "timeStep",
    "taylorTerms", "zonotopeOrder", "enlarge", "fuel"]
  let ⟨n, m, g⟩ ← parseDynTrees dops req
  let options : LinearSys.ReachFloatOptions 𝕋 :=
    { Δt := ← dops.readExact "timeStep" (← scalarField req "timeStep"),
      η := ← natField req "taylorTerms", ρ := ← natField req "zonotopeOrder" }
  match NonlinearSys.innerErrorFloat (← natField req "p") g
      (← parseVecFixed dops.readExact m (← field req "u")) options
      (← dops.readExact "enlarge" (← scalarField req "enlarge")) (← natField req "fuel")
      (← parseIntervalVecFixed dops.readExact n (← field req "X"))
      (← parseVecFixed dops.readExact n (← field req "abstrerr")) with
  | none => throw "innerError: the outer step failed, or a tree is not certified smooth around it"
  | some (A, xs, Z, err) =>
    if !noNaN (𝕋 := 𝕋) (xs, Z, err) then throw "innerError: a float is NaN"
    else pure [("A", printMat dops.showExact A), ("xs", printVec dops.showExact xs),
      ("error", printZonotope dops.showExact Z), ("abstrerr", printVec dops.showExact err)]

/-- `nonlinearSys.innerCut`. -/
private def aux_innerCut (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "innerCut" req ["A", "M", "K", "timeStep", "C", "d", "X", "xs", "error", "Y"]
  let ⟨n, xs⟩ ← parseVecDyn dops.readExact (← field req "xs")
  let ⟨k, C⟩ ← parseMatColsFixed dops.readExact n (← field req "C")
  let d ← parseVecFixed dops.readExact k (← field req "d")
  let X ← parseIntervalVecFixed dops.readExact n (← field req "X")
  let Y ← parseIntervalVecFixed dops.readExact n (← field req "Y")
  let Z ← parseZonotopeFixed dops.readExact n (← field req "error")
  match NonlinearSys.innerCutFloat (← aux_matrix dops n n (← field req "A"))
      (← aux_matrix dops n n (← field req "M")) (← aux_matrix dops n n (← field req "K"))
      (← dops.readExact "timeStep" (← scalarField req "timeStep")) C d X xs Z.interval Y with
  | none => pure [("offset", Json.null)]
  | some R => pure [("normal", printMat dops.showExact R.normal),
      ("offset0", printVec dops.showExact R.offset₀), ("offset", printVec dops.showExact R.offset),
      ("center", printVec dops.showExact R.center), ("radius", printVec dops.showExact R.radius)]

/-- `nonlinearSys.innerBoxHeld`. -/
private def aux_innerBoxHeld (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "innerBoxHeld" req ["C", "d", "X"]
  let ⟨k, n, C⟩ ← parseMatDyn dops.readExact (← field req "C")
  let X ← parseIntervalVecFixed dops.readExact n (← field req "X")
  pure [("held", Json.bool (X.holdsRows C
    (← parseVecFixed dops.readExact k (← field req "d"))))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every op of this file, with its class. -/
def innerStepOpNames : List String := ["nonlinearSys.innerBoxHeld", "nonlinearSys.innerCut",
  "nonlinearSys.innerError"]

/-- `nonlinearSys.<name>`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleInnerStepOp (dops : DtypeOps 𝕋) (name : String) (req : Json) : Option Resp :=
  match name with
  | "innerError" => some (aux_innerError dops req)
  | "innerCut" => some (aux_innerCut dops req)
  | "innerBoxHeld" => some (aux_innerBoxHeld dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
