import CORALean.Global.LinProg.Certify.Theorems.CertifyAffineSound
import CORALean.Global.LinProg.LinprogFloat
import CORALean.Global.LinProg.Certify.Operations.Certify
import CORALean.Global.LinProg.Certify.Operations.ScaleRows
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
`certify` true they are checked at `nearest` too (`linprog_certify`), the bounds as the solver's.
`global.linprogScale` scales the rows of a program (`LinProg.scaleRows_feasible`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       16-December-2026
-- Last update:   24-December-2026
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


/-- The program of the request: matrices of `n` columns and as many rows as right-hand sides. -/
private def aux_program (dops : DtypeOps 𝕋) (req : Json) : Except String (LinProg 𝕋) := do
  let lp : LinProg 𝕋 :=
    { n := ← natField req "n", f := #[], Aineq := ← readFloatScalars dops req "Aineq",
      bineq := ← readFloatScalars dops req "bineq", Aeq := ← readFloatScalars dops req "Aeq",
      beq := ← readFloatScalars dops req "beq", lb := ← readFloatScalars dops req "lb",
      ub := ← readFloatScalars dops req "ub" }
  if lp.Aineq.size ≠ 0 && lp.Aineq.size ≠ lp.n * lp.bineq.size ||
      lp.Aeq.size ≠ 0 && lp.Aeq.size ≠ lp.n * lp.beq.size then
    throw "linprog: `Aineq` and `Aeq` must have `n` columns and a row per right-hand side"
  pure lp


/-- The affine form of the request, `G` (row-major, `n` columns) a row per entry of `c`: the costs
are then directions `d` of `dᵀ(c + Gx)`. -/
private def aux_affine (dops : DtypeOps 𝕋) (req : Json) (n : ℕ) (checked : Bool) :
    Except String (Option (Array (Array 𝕋) × Array 𝕋)) := do
  if (fieldOpt req "c").isNone && (fieldOpt req "G").isNone then return none
  if !checked then throw "linprog: `G` and `c` need `certify`"
  let c ← readFloatScalars dops req "c"
  let G ← readFloatScalars dops req "G"
  if G.size ≠ c.size * n then throw "linprog: `G` needs `n` columns and a row per entry of `c`"
  pure (some ((List.range c.size).toArray.map fun i => G.extract (i * n) ((i + 1) * n), c))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.linprog`: CORA.cpp's solver on the program for each cost. -/
def handleLinprog (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linprog" req ["n", "Aineq", "bineq", "Aeq", "beq", "lb", "ub", "costs", "G", "c",
    "certify"]
  let certify ← certifyField req
  -- the program and its costs; checked, a row with the offset `"inf"` is left out
  let checked := dops.guaranteed || certify
  let req := if !checked then req else
    let n := (req.getObjValAs? Nat "n").toOption.getD 0
    dropVacuousRows req "Aineq" "bineq" (some n)
  let lp ← aux_program dops req
  let costs ← (← arrField req "costs").toList.mapM fun c =>
    readFloatScalars dops (Json.mkObj [("cost", c)]) "cost"
  let affine ← aux_affine dops req lp.n checked
  let m := (affine.map (·.2.size)).getD lp.n
  if (lp.lb.size ≠ 0 && lp.lb.size ≠ lp.n) || (lp.ub.size ≠ 0 && lp.ub.size ≠ lp.n) ||
      costs.any (fun c => c.size ≠ 0 && c.size ≠ m) then
    throw "linprog: `lb` and `ub` need `n` entries or none, a cost `n`, with `c` as many as `c`"
  -- the answers checked: at a guaranteed dtype with the bounds as rows, else as they are
  if checked then
    -- no certificate for data that is not finite; an infinite bound of a variable is none
    let used := ["costs"] ++ (if lp.Aineq.isEmpty then [] else ["Aineq", "bineq"]) ++
      (if lp.Aeq.isEmpty then [] else ["Aeq", "beq"]) ++
      (if affine.isSome then ["G", "c"] else [])
    if !finiteFields req used then
      return [("raised", Json.null), ("results",
        Json.arr (costs.map fun _ => aux_showCertificate dops ⟨none, none, none, false⟩).toArray)]
    let lp ← if dops.guaranteed then
        pure (lp.withBoundRows (← readFloatBounds dops req "lb") (← readFloatBounds dops req "ub"))
      else pure lp
    let qs := match affine with
      | none => lp.certify costs
      | some (G, c) => lp.certifyAffine G c costs
    match qs with
    | .error e => pure [("raised", Json.str e), ("results", Json.arr #[])]
    | .ok qs => pure [("raised", Json.null),
        ("results", Json.arr (qs.map fun q => aux_showCertificate dops q.2).toArray)]
  else
    -- the results, or the error CORA.cpp raises
    match linprogFloat lp costs with
    | .error e => pure [("raised", Json.str e), ("results", Json.arr #[])]
    | .ok rs =>
      pure [("raised", Json.null), ("results", Json.arr (rs.map (aux_showResult dops)).toArray)]

/-- `global.linprogScale`: the rows of the program scaled by powers of two, CORA.cpp's
`linprog_scale_rows` with `keep` (`LinProg.scaleRows`). -/
def handleLinprogScale (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linprogScale" req ["n", "Aineq", "bineq", "Aeq", "beq", "keep"]
  let keep := ToRat.toRat (← readFloatScalar dops "keep" (← field req "keep"))
  let S := (← aux_program dops req).scaleRows keep
  let show' := showFloatScalars dops
  pure [("Aineq", show' S.Aineq), ("bineq", show' S.bineq), ("Aeq", show' S.Aeq),
    ("beq", show' S.beq)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
