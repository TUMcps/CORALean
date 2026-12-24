import CORALean.Examples.Oracle.Ops.SteeringOps
import CORALean.Examples.Oracle.Ops.ExactTimeOps
import CORALean.Examples.Oracle.Ops.ExprOps
import CORALean.Examples.Oracle.Ops.LinprogOps
import CORALean.Examples.Oracle.Ops.TrajectoryOps
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.Global.VertexTensor

/-!
# The class `global` of the oracle

The ops of CORA.cpp's own algorithms that no CORA class has: the simplex solver (`linprog`,
`linprogScale`) and the exact time (`exactTime`, `timeSetdiff`), the symbolic expressions (`expr`,
`exprSubstitute`), the trajectories (`trajectory`) and the vertices of a batch (`vertexTensor`).

## Inputs
* `dops` – dtype operations
* `name` – the op's name without `global.`
* `req` – request

## Output
* the response fields, or an error message; `none` for a name this class does not serve
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `global.vertexTensor`: the vertex lists `members` of a batch, each vertex a list of scalars, as
rows of one count (`CORALean.vertexTensor`); a row of NaN is `null`. -/
private def aux_vertexTensor (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "vertexTensor" req ["members"]
  let members ← (← arrField req "members").toList.mapM fun j => match j with
    | .arr vs => vs.toList.mapM fun v => readFloatScalars dops (Json.mkObj [("v", v)]) "v"
    | _ => throw "vertexTensor: a member is a list of vertices"
  pure [("rows", Json.arr ((vertexTensor members).toArray.map fun rows =>
    Json.arr (rows.toArray.map fun
      | some v => showFloatScalars dops v
      | none => Json.null)))]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `"global.<name>"`; `none` if not served. -/
def handleGlobalOp (dops : DtypeOps 𝕋) (name : String) (req : Json) : Option Resp :=
  match name with
  | "linprog" => some (handleLinprog dops req)
  | "exactTime" => some (handleExactTime dops req)
  | "expr" => some (handleExpr dops req)
  | "linprogScale" => some (handleLinprogScale dops req)
  | "horizonStep" => some (handleHorizonStep dops req)
  | "vertexTensor" => some (aux_vertexTensor dops req)
  | "exprSubstitute" => some (handleExprSubstitute dops req)
  | "timeSetdiff" => some (handleTimeSetdiff req)
  | "trajectory" => some (handleTrajectory dops req)
  | _ => none

/-- The ops of the class `global`. -/
def globalOpNames : List String :=
  ["linprog", "exactTime", "expr", "exprSubstitute", "timeSetdiff", "trajectory",
    "linprogScale", "vertexTensor", "horizonStep"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
