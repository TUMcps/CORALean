import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `linParamSys.inputSeries`: the input solution of one step

`LinParamSys.inputSeriesFloat` from `B`, `c`, `U` (centered), `uTrans`, the series (`zonoPowers`,
`intPowers`, `rem`), the step `r`, the factorials `fact` (`(j+1)!`), the lower ends `lowers` of the
boxes, Liou's `phi` and `normA`, whether the inputs hold the origin (`holds`) and the `order`. The
reply is the input solution `Z`, its constant part `trans` and the curvature `correction`. At
`nearest` only: `fact`, `lowers` and `phi` are the backend's libm.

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

/-- An interval matrix of the wire of the dimension `n`. -/
private def aux_interval (dops : DtypeOps 𝕋) (n : Nat) (name : String) (j : Json) :
    Except String (Interval (Mat 𝕋 n n)) := do
  let ⟨rows, M⟩ ← parseIntervalMatColsFixed dops.readExact n j
  if hr : rows = n then pure (hr ▸ M) else throw s!"`{name}` has {rows} rows, expected {n}"

/-- A matrix zonotope of the wire of the dimension `n`. -/
private def aux_matZonotope (dops : DtypeOps 𝕋) (n : Nat) (j : Json) :
    Except String (Zonotope (Mat 𝕋 n n)) := do
  let ⟨r, c, Z⟩ ← parseMatZonotope dops.readExact j
  if h : r = n ∧ c = n then
    (by obtain ⟨rfl, rfl⟩ := h; exact pure Z)
  else throw s!"a power is {r}×{c}, expected {n}×{n}"

/-- Scalars of the wire. -/
private def aux_scalars (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (List 𝕋) := do
  match j.getArr? with
  | .ok a => a.toList.mapM fun x => do
      dops.readExact name (← scalarField (Json.mkObj [(name, x)]) name)
  | .error _ => throw s!"`{name}` must be an array"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linParamSys.inputSeries`: `LinParamSys.inputSeriesFloat`. -/
def handleInputSeries (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  -- the guaranteed dtypes are refused, the fields are the system, the series and the weights
  dops.requireUnguaranteed "inputSeries"
  checkFields "inputSeries" req ["B", "c", "U", "uTrans", "zonoPowers", "intPowers", "rem", "r",
    "fact", "lowers", "phi", "normA", "holds", "order"]
  let cc ← parseVecDyn dops.readExact (← field req "c")
  let n := cc.1
  let dU ← parseZonotope dops.readExact (← field req "U")
  -- the input matrix, when the system has one
  let B ← match fieldOpt req "B" with
    | none => pure none
    | some jB => some <$> aux_matrix dops n dU.n "B" jB
  let uTrans ← parseVecFixed dops.readExact dU.n (← field req "uTrans")
  -- the series: the matrix-zonotope powers, the interval powers and the remainder
  let zonoPowers ← (← arrField req "zonoPowers").toList.mapM (aux_matZonotope dops n)
  let intPowers ← (← arrField req "intPowers").toList.mapM (aux_interval dops n "power")
  let rem ← aux_interval dops n "rem" (← field req "rem")
  let holds ← match (← field req "holds").getBool? with
    | .ok b => pure b
    | .error _ => throw "`holds` must be a boolean"
  let res := LinParamSys.inputSeriesFloat B cc.2 dU.Z uTrans zonoPowers intPowers rem
    (← dops.readExact "r" (← scalarField req "r")) (← aux_scalars dops "fact" (← field req "fact"))
    (← aux_scalars dops "lowers" (← field req "lowers"))
    (← dops.readExact "phi" (← scalarField req "phi"))
    (← dops.readExact "normA" (← scalarField req "normA")) holds (← natField req "order")
  pure [("Z", printZonotope dops.showExact res.1), ("trans", printZonotope dops.showExact res.2.1),
    ("correction", printZonotope dops.showExact res.2.2)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
