import CORALean.Global.LinProg.LinprogFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `global.linprog`: CORA.cpp's dense linear program solver

`linprogFloat` of the program `n`, `Aineq`, `bineq`, `Aeq`, `beq`, `lb`, `ub` (lists of scalars,
the matrices row-major with `n` columns, a missing or empty field meaning none) for each cost of
`costs`. The reply is `raised`, the error CORA.cpp raises (`null` if none), and `results`: per
cost `status` (`optimal`, `infeasible`, `unbounded`), `x`, `fval`, `dualIneq` and `dualEq`. A
scalar is `"m*2^e"`, `null` for NaN, `"inf"` or `"-inf"`. At `nearest` only: the solver branches
on rounded values.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A result for the wire. -/
private def aux_showResult (dops : DtypeOps 𝕋) (r : LinProgResult 𝕋) : Json :=
  let status := match r.status with
    | .optimal => "optimal"
    | .infeasible => "infeasible"
    | .unbounded => "unbounded"
  Json.mkObj [("status", Json.str status), ("x", showFloatScalars dops r.x),
    ("fval", showFloatScalar dops r.fval), ("dualIneq", showFloatScalars dops r.dualIneq),
    ("dualEq", showFloatScalars dops r.dualEq)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.linprog`: CORA.cpp's solver on the program for each cost. -/
def handleLinprog (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linprog" req ["n", "Aineq", "bineq", "Aeq", "beq", "lb", "ub", "costs"]
  if dops.guaranteed then
    throw s!"linprog: not served at the guaranteed dtype `{dops.label}`: the solver branches on \
      rounded values; use dtype `nearest`"
  -- the program and its costs
  let lp : LinProg 𝕋 :=
    { n := ← natField req "n", f := #[], Aineq := ← readFloatScalars dops req "Aineq",
      bineq := ← readFloatScalars dops req "bineq", Aeq := ← readFloatScalars dops req "Aeq",
      beq := ← readFloatScalars dops req "beq", lb := ← readFloatScalars dops req "lb",
      ub := ← readFloatScalars dops req "ub" }
  let costs ← (← arrField req "costs").toList.mapM fun c =>
    readFloatScalars dops (Json.mkObj [("cost", c)]) "cost"
  -- the matrices have `n` columns and as many rows as right-hand sides
  if lp.Aineq.size ≠ 0 && lp.Aineq.size ≠ lp.n * lp.bineq.size ||
      lp.Aeq.size ≠ 0 && lp.Aeq.size ≠ lp.n * lp.beq.size then
    throw "linprog: `Aineq` and `Aeq` must have `n` columns and a row per right-hand side"
  if (lp.lb.size ≠ 0 && lp.lb.size ≠ lp.n) || (lp.ub.size ≠ 0 && lp.ub.size ≠ lp.n) ||
      costs.any (fun c => c.size ≠ 0 && c.size ≠ lp.n) then
    throw "linprog: `lb`, `ub` and every cost must have `n` entries or none"
  -- the results, or the error CORA.cpp raises
  match linprogFloat lp costs with
  | .error e => pure [("raised", Json.str e), ("results", Json.arr #[])]
  | .ok rs =>
    pure [("raised", Json.null), ("results", Json.arr (rs.map (aux_showResult dops)).toArray)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
