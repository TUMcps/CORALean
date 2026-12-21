import CORALean.Global.LinProg.LinprogFloat
import CORALean.Global.LinProg.Certify.Operations.Certify
import CORALean.Global.LinProg.Certify.Operations.WithBoundRows
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `global.linprog`: CORA.cpp's dense linear program solver

`linprogFloat` of the program `n`, `Aineq`, `bineq`, `Aeq`, `beq`, `lb`, `ub` (scalars, matrices
row-major with `n` columns, a missing field meaning none) for each cost of `costs`; `raised` is the
error CORA.cpp raises. At `nearest` per cost `status`, `x`, `fval`, `dualIneq`, `dualEq`. At a
guaranteed dtype the bounds are rows (`LinProg.withBoundRows`) and the answers are checked
(`LinProg.certify_sound`): per cost `lower` (below every feasible cost), `x` (a feasible point),
`upper` (above its cost), `empty` (no feasible point), `null` or `false` where unproved. With
`certify` true the answers are checked at `nearest` too, CORA.cpp's `linprog_certify`: the program
as it is, its bounds `lb`, `ub` read as the solver reads them (the dtype has the infinities).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   21-December-2026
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

/-- A certificate for the wire. -/
private def aux_showCertificate (dops : DtypeOps 𝕋) (q : LinProgCertificate 𝕋) : Json :=
  Json.mkObj [("lower", showCertified dops q.lower), ("upper", showCertified dops q.upper),
    ("x", match q.point with
      | some p => Json.arr (p.map fun v => Json.str (dops.showExact v))
      | none => Json.null),
    ("empty", Json.bool q.empty)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.linprog`: CORA.cpp's solver on the program for each cost. -/
def handleLinprog (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linprog" req ["n", "Aineq", "bineq", "Aeq", "beq", "lb", "ub", "costs", "certify"]
  let certify ← certifyField req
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
  -- the answers checked: at a guaranteed dtype with the bounds as rows, else as they are
  if dops.guaranteed || certify then
    let lp ← if dops.guaranteed then
        pure (lp.withBoundRows (← readFloatBounds dops req "lb") (← readFloatBounds dops req "ub"))
      else pure lp
    match lp.certify costs with
    | .error e => pure [("raised", Json.str e), ("results", Json.arr #[])]
    | .ok qs => pure [("raised", Json.null),
        ("results", Json.arr (qs.map fun q => aux_showCertificate dops q.2).toArray)]
  else
    -- the results, or the error CORA.cpp raises
    match linprogFloat lp costs with
    | .error e => pure [("raised", Json.str e), ("results", Json.arr #[])]
    | .ok rs =>
      pure [("raised", Json.null), ("results", Json.arr (rs.map (aux_showResult dops)).toArray)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
