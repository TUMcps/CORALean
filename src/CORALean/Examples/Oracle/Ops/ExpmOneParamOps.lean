import CORALean.ContDynamics.LinearSys.Operations.ExpmOneParamSeriesFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `matZonotope.expmOneParamSeries`: the series of a matrix zonotope with one generator

`MatExp.expmOneParamSeriesFloat` of `M(b) = C + b G` for the step `r`, the order `N`, the powers
`rp` of `r` and the weights `fk` (`r^k/k!`), `k = 1` to `N`, and the input `c + b g` if `c`, `g`
are given. The reply is the enclosure `{c, G}`, the `remainder` (`null` where `e^M` has no
halving count), the `powers` and the `input` terms `{c, G}` (columns). At `nearest` only: the
weights are the backend's libm.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float FloatOps
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A matrix of the wire with `r` rows and `c` columns. -/
private def aux_matrix (dops : DtypeOps 𝕋) (r c : Nat) (name : String) (j : Json) :
    Except String (Mat 𝕋 r c) := do
  let ⟨rows, M⟩ ← parseMatColsFixed dops.readExact c j
  if hr : rows = r then pure (hr ▸ M) else throw s!"`{name}` has {rows} rows, expected {r}"

/-- Scalars of the wire. -/
private def aux_scalars (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (List 𝕋) := do
  match j.getArr? with
  | .ok a => a.toList.mapM fun x => do
      dops.readExact name (← scalarField (Json.mkObj [(name, x)]) name)
  | .error _ => throw s!"`{name}` must be an array"

/-- A center and generators for the wire. -/
private def aux_show' {r c : Nat} (dops : DtypeOps 𝕋) (center : Mat 𝕋 r c)
    (gens : List (Mat 𝕋 r c)) : Json :=
  Json.mkObj [("c", printMat dops.showExact center),
    ("G", Json.arr (gens.toArray.map fun M => Json.mkObj [("M", printMat dops.showExact M)]))]

/-- A matrix zonotope for the wire. -/
private def aux_show {r c : Nat} (dops : DtypeOps 𝕋) (Z : Zonotope (Mat 𝕋 r c)) : Json :=
  aux_show' dops Z.c ((List.finRange Z.h).map Z.G)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `matZonotope.expmOneParamSeries`: `MatExp.expmOneParamSeriesFloat`. -/
def handleExpmOneParamSeries (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  -- the guaranteed dtypes are refused, the fields are the matrices, the step and the weights
  dops.requireUnguaranteed "expmOneParamSeries"
  checkFields "expmOneParamSeries" req ["C", "G", "r", "order", "rp", "fk", "c", "g"]
  let dC ← parseMatDyn dops.readExact (← field req "C")
  let n := dC.r
  if hc : dC.c = n then
    let C : Mat 𝕋 n n := cast (congrArg (Mat 𝕋 dC.r) hc) dC.M
    let G ← aux_matrix dops n n "G" (← field req "G")
    -- the input c + b g, when the request has one
    let inp ← match fieldOpt req "c" with
      | none => pure none
      | some jc => pure (some (← aux_matrix dops n 1 "c" jc,
          ← aux_matrix dops n 1 "g" (← field req "g")))
    let res := MatExp.expmOneParamSeriesFloat C G
      (← dops.readExact "r" (← scalarField req "r")) (← natField req "order")
      (← aux_scalars dops "rp" (← field req "rp"))
      (← aux_scalars dops "fk" (← field req "fk")) inp
    -- the enclosure, the remainder, the powers and the input terms
    pure [("enclosure", aux_show dops res.1),
      ("remainder", match res.2.1 with
        | none => Json.null
        | some I => printIntervalMat dops.showExact I),
      ("powers", Json.arr (res.2.2.1.toArray.map (aux_show dops))),
      ("input", match res.2.2.2 with
        | none => Json.null
        | some (c, gs) => aux_show' dops c gs)]
  else throw s!"`C` must be square, not {dC.r}×{dC.c}"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
