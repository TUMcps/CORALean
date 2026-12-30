import CORALean.Global.Float.WithinTolQuot
import CORALean.ContSet.PolyZonotope.Float.Operations.DrawIds
import CORALean.Examples.Oracle.Ops.CheckDynamicsOps
import CORALean.Examples.Oracle.Ops.SpaceExOps
import CORALean.Examples.Oracle.Ops.SteeringOps
import CORALean.Examples.Oracle.Ops.ExactTimeOps
import CORALean.Examples.Oracle.Ops.ExprOps
import CORALean.Examples.Oracle.Ops.LinprogOps
import CORALean.Examples.Oracle.Ops.TrajectoryOps
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.Global.ScalarIntervalFloat
import CORALean.Global.VertexTensor

/-!
# The class `global` of the oracle

The ops of CORA.cpp's own algorithms that no CORA class has: the simplex solver (`linprog`,
`linprogScale`) and the exact time (`exactTime`, `timeSetdiff`), the symbolic expressions (`expr`,
`exprSubstitute`), the trajectories (`trajectory`), the vertices of a batch (`vertexTensor`) and
the identifiers of factors (`drawIds`) and CORA.cpp's interval of two scalars
(`scalarInterval`). The steps of the SpaceEx converter are in `SpaceExOps.lean`.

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


/-- `global.drawIds`: the identifiers that the `requests` draw from the counter `top` on (`0`
when absent), `{"draw": n}` or `{"reserve": ids}` each (`PolyZonotope.drawIds`). -/
private def aux_drawIds (req : Json) : Resp := do
  checkFields "drawIds" req ["requests", "top"]
  let int (j : Json) : Except String ℤ := match j.getInt? with
    | .ok k => pure k
    | .error _ => throw "drawIds: an identifier is an integer"
  let requests ← (← arrField req "requests").toList.mapM fun j => do
    checkFields "drawIds" j ["draw", "reserve"]
    match fieldOpt j "draw", fieldOpt j "reserve" with
    | some _, none => pure (.inl (← natField j "draw"))
    | none, some _ => pure (.inr (← (← arrField j "reserve").toList.mapM int))
    | _, _ => throw "drawIds: a request is `draw` or `reserve`"
  let top ← match fieldOpt req "top" with
    | none => pure 0
    | some j => int j
  pure [("ids", Lean.toJson (PolyZonotope.drawIds top requests))]


/-- `global.scalarInterval`: the sum and the product of the intervals `a` and `b`, two ends each
(`scalarPlusFloat`, `scalarTimesFloat`). -/
private def aux_scalarInterval (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "scalarInterval" req ["a", "b"]
  let ends (name : String) : Except String (𝕋 × 𝕋) := do
    let #[lo, hi] := ← readFloatScalars dops req name
      | throw s!"scalarInterval: `{name}` is a list of two ends"
    pure (lo, hi)
  let a ← ends "a"
  let b ← ends "b"
  let shown (I : 𝕋 × 𝕋) : Json := showFloatScalars dops #[I.1, I.2]
  pure [("sum", shown (scalarPlusFloat a b)), ("product", shown (scalarTimesFloat a b))]


/-- `global.withinTol`: CORA.cpp's tolerance comparison of two lists of numbers, entry by entry
(`withinTolQuot`). -/
private def aux_withinTol (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "withinTol" req ["a", "b", "tol"]
  let a ← readFloatScalars dops req "a"
  let b ← readFloatScalars dops req "b"
  let #[tol] := ← readFloatScalars dops req "tol"
    | throw "withinTol: `tol` is a list of one number"
  if a.size ≠ b.size then throw "withinTol: `a` and `b` differ in length"
  pure [("value", Lean.toJson (Array.zipWith (fun x y => withinTolQuot tol x y) a b))]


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
  | "drawIds" => some (aux_drawIds req)
  | "scalarInterval" => some (aux_scalarInterval dops req)
  | "withinTol" => some (aux_withinTol dops req)
  | "exprAffine" => some (handleSpaceExAffine dops req)
  | "spaceexCondition" => some (handleSpaceExCondition dops req)
  | "spaceexRegion" => some (handleSpaceExRegion dops req)
  | "spaceexInitial" => some (handleSpaceExInitial dops req)
  | "spaceexProduct" => some (handleSpaceExProduct dops req)
  | _ => handleSimulationCheckOp dops name req

/-- The ops of the class `global`. -/
def globalOpNames : List String :=
  ["linprog", "exactTime", "expr", "exprSubstitute", "timeSetdiff", "trajectory",
    "linprogScale", "vertexTensor", "horizonStep", "drawIds",
    "scalarInterval",
    "withinTol", "exprAffine", "spaceexCondition", "spaceexRegion", "spaceexInitial",
    "spaceexProduct", "checkTrajectory", "checkJump",
    "checkLeastSquares", "checkInside", "checkInvariant", "checkGuardCut", "checkGuardReach",
    "checkArxModel"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
