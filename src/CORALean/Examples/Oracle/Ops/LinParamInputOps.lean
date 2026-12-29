import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesConstFloat
import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesOneParamFloat
import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesVaryingFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The input solution of one step: `linParamSys.inputSeries` and its other forms

`inputSeries` takes a matrix zonotope `A` of one generator and `taylorTerms` and runs
`LinParamSys.inputSeriesOneParamFloat`; `inputSeriesConst` and `inputSeriesVarying` take any `A` and
`intermediateTerms` too, for constant and for time-varying parameters; all at every dtype.
`inputSeriesSupplied` takes the series itself and only at an unguaranteed dtype, since nothing
checks that the powers are those of the system. The reply is `Z`, `trans`, `correction` and `F`.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       17-December-2026
-- Last update:   29-December-2026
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


/-- The system's inputs, the step and the order of a request. -/
private def aux_inputs (dops : DtypeOps 𝕋) (req : Json) : Except String
    ((n : Nat) × (m : Nat) × Option (Mat 𝕋 n m) × Vec 𝕋 n × Zonotope (Vec 𝕋 m) × Vec 𝕋 m × 𝕋 ×
      Nat) := do
  let cc ← parseVecDyn dops.readExact (← field req "c")
  let dU ← parseZonotope dops.readExact (← field req "U")
  let B ← match fieldOpt req "B" with
    | none => pure none
    | some jB => some <$> aux_matrix dops cc.1 dU.n "B" jB
  let uTrans ← parseVecFixed dops.readExact dU.n (← field req "uTrans")
  let r ← dops.readExact "r" (← scalarField req "r")
  let order ← natField req "order"
  pure ⟨cc.1, dU.n, B, cc.2, dU.Z, uTrans, r, order⟩

/-- The reply: the three sets and the mapping. -/
private def aux_reply (dops : DtypeOps 𝕋) {n : Nat} (res : LinParamSys.InputSeries 𝕋 n)
    (F : Interval (Mat 𝕋 n n)) : List (String × Json) :=
  [("Z", printZonotope dops.showExact res.input),
    ("trans", printZonotope dops.showExact res.trans),
    ("correction", printZonotope dops.showExact res.correction),
    ("F", printIntervalMat dops.showExact F)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linParamSys.inputSeries`: the series of a one-generator `A`. -/
def handleInputSeries (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "inputSeries" req ["B", "c", "U", "uTrans", "r", "order", "A", "taylorTerms"]
  let ⟨n, _, B, c, U, uTrans, r, order⟩ ← aux_inputs dops req
  let A ← aux_matZonotope dops n (← field req "A")
  let η ← natField req "taylorTerms"
  let some (res, F) := LinParamSys.inputSeriesOneParamFloat B c U uTrans A r η order
    | throw "no bound: `A` needs one generator and a larger `taylorTerms`"
  pure (aux_reply dops res F)

/-- `linParamSys.inputSeriesVarying`: the mixed series of independent powers, for time-varying
parameters. -/
def handleInputSeriesVarying (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "inputSeriesVarying" req
    ["B", "c", "U", "uTrans", "r", "order", "A", "taylorTerms", "intermediateTerms"]
  let ⟨n, _, B, c, U, uTrans, r, order⟩ ← aux_inputs dops req
  let A ← aux_matZonotope dops n (← field req "A")
  let η ← natField req "taylorTerms"
  let k ← natField req "intermediateTerms"
  let some (res, F) := LinParamSys.inputSeriesVaryingFloat B c U uTrans A r k η order
    | throw "no bound: `intermediateTerms` is between 1 and `taylorTerms`, which must be larger \
        than `normA * r - 2`"
  pure (aux_reply dops res F)

/-- `linParamSys.inputSeriesConst`: the series at constant parameters, any number of them. -/
def handleInputSeriesConst (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "inputSeriesConst" req
    ["B", "c", "U", "uTrans", "r", "order", "A", "taylorTerms", "intermediateTerms"]
  let ⟨n, _, B, c, U, uTrans, r, order⟩ ← aux_inputs dops req
  let A ← aux_matZonotope dops n (← field req "A")
  let η ← natField req "taylorTerms"
  let k ← natField req "intermediateTerms"
  let some (res, F) := LinParamSys.inputSeriesConstFloat B c U uTrans A r k η order
    | throw "no bound: several generators need 2 <= `intermediateTerms` < `taylorTerms`, which \
        must be larger than `normA * r - 2`"
  pure (aux_reply dops res F)

/-- `linParamSys.inputSeriesSupplied`: a supplied series, at an unguaranteed dtype. -/
def handleInputSeriesSupplied (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  dops.requireUnguaranteed "inputSeries with a supplied series"
  checkFields "inputSeriesSupplied" req ["B", "c", "U", "uTrans", "r", "order", "zonoPowers",
    "intPowers", "rem", "normA"]
  let ⟨n, _, B, c, U, uTrans, r, order⟩ ← aux_inputs dops req
  let zonoPowers ← (← arrField req "zonoPowers").toList.mapM (aux_matZonotope dops n)
  let intPowers ← (← arrField req "intPowers").toList.mapM (aux_interval dops n "power")
  let rem ← aux_interval dops n "rem" (← field req "rem")
  let normA ← dops.readExact "normA" (← scalarField req "normA")
  let some res := LinParamSys.inputSeriesFloat B c U uTrans zonoPowers intPowers rem r normA order
    | throw "no bound: `normA * r / (taylorTerms + 2)` is not below `1`"
  pure (aux_reply dops res (LinParamSys.tieFloat zonoPowers intPowers rem))

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
