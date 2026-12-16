import CORALean.ContDynamics.LinearSys.Operations.LinErrorBoundFloat
import CORALean.ContDynamics.LinearSys.Operations.LinErrorBoundInitFloat
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# `linearSys.linErrorBound`: CORA's `linErrorBound` replayed call by call

`LinearSys.linErrorBoundInitFloat` of `emax` and `tFinal`, then the `events` in order: a method of
`LinearSys.linErrorBoundFloat` (`{"m": name, ...}`, CORA.cpp's argument names), or `set`, a
property `priv_reach_adaptive` assigns itself (`field`, `value`, and `k`, `kIter` where indexed).
The reply is each event's output (`null` for none) and the final state; a refused constructor or
fit ends it (`"failed": true`, the fit's output too, the state the one before it). A scalar is
`"m*2^e"`, `null` for NaN, `"inf"` or `"-inf"`. At `nearest` only: the methods branch on rounded
values. `computeErrorBoundReduction` takes `e^{A tFinal/100}` (`eAdt`), the backend's exponential.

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

/-- Newton steps of a square root (unused at `nearest`). -/
private def aux_p : ℕ := 60

/-- A scalar of the wire: `null` is NaN, `"inf"` and `"-inf"` the infinities. -/
private def aux_readScalar (dops : DtypeOps 𝕋) (name : String) (j : Json) : Except String 𝕋 :=
  match j with
  | Json.null => pure (divUp zero zero)
  | Json.str "inf" => pure (divUp one zero)
  | Json.str "-inf" => pure (neg (divUp one zero))
  | _ => do dops.readExact name (← scalarField (Json.mkObj [(name, j)]) name)

/-- A scalar for the wire. -/
private def aux_showScalar (dops : DtypeOps 𝕋) (x : 𝕋) : Json :=
  let inf : 𝕋 := divUp one zero
  if ToRat.isNaN x then Json.null
  else if le inf x then Json.str "inf"
  else if le x (neg inf) then Json.str "-inf"
  else Json.str (dops.showExact x)

/-- A field scalar. -/
private def aux_scalar (dops : DtypeOps 𝕋) (j : Json) (name : String) : Except String 𝕋 := do
  aux_readScalar dops name (← field j name)

/-- A field Boolean. -/
private def aux_bool (j : Json) (name : String) : Except String Bool := do
  match (← field j name).getBool? with
  | .ok b => pure b
  | .error _ => throw s!"field `{name}` must be a Boolean"

/-- A field list of scalars. -/
private def aux_scalars (dops : DtypeOps 𝕋) (j : Json) (name : String) :
    Except String (List 𝕋) := do
  (← arrField j name).toList.mapM (aux_readScalar dops name)

/-- `l` with entry `k` set to `v`, grown by `d` as MATLAB grows an array. -/
private def aux_set {α : Type} (l : List α) (k : ℕ) (d v : α) : List α :=
  (l ++ List.replicate (k + 1 - l.length) d).set k v

/-- `l` with entry `[k][i]` set to `v`, grown by `d`. -/
private def aux_put {α : Type} (l : List (List α)) (k i : ℕ) (d v : α) : List (List α) :=
  aux_set l k [] (aux_set (l.getD k []) i d v)

/-- The state for the wire. -/
private def aux_showState (dops : DtypeOps 𝕋) (b : LinearSys.LinErrorBound 𝕋) : Json :=
  -- scalars, lists, lists of lists and the brackets
  let s := aux_showScalar dops
  let l1 := fun l : List 𝕋 => Json.arr (l.map s).toArray
  let l2 := fun l : List (List 𝕋) => Json.arr (l.map l1).toArray
  let lb := fun l : List (List Bool) =>
    Json.arr (l.map fun r => Json.arr (r.map Json.bool).toArray).toArray
  let br := fun x : LinearSys.LinErrorBound.Bracket 𝕋 => Json.mkObj
    [("timeStep", s x.timeStep), ("err", s x.err), ("perc", s x.perc), ("ok", Json.bool x.ok)]
  -- every property under its name
  Json.mkObj [("emax", s b.emax), ("tFinal", s b.tFinal), ("timeSteps", l2 b.timeSteps),
    ("stepAcc", l2 b.stepAcc), ("stepRed", l1 b.stepRed), ("seqNonacc", l2 b.seqNonacc),
    ("cumAcc", l1 b.cumAcc), ("cumRed", l1 b.cumRed), ("boundAcc", l2 b.boundAcc),
    ("boundRed", l2 b.boundRed), ("boundRedMax", s b.boundRedMax), ("boundRem", l2 b.boundRem),
    ("boundRemacc", l1 b.boundRemacc), ("boundAccOk", lb b.boundAccOk),
    ("boundNonaccOk", lb b.boundNonaccOk), ("idvPUtkplus1", l2 b.idvPUtkplus1),
    ("idvF", l2 b.idvF), ("idvG", l2 b.idvG), ("idvLinComb", l2 b.idvLinComb),
    ("idvPUtauk", l2 b.idvPUtauk), ("useApproxFun", Json.bool b.useApproxFun),
    ("coeffPUtkplus1", l1 [b.coeffPUtkplus1.1, b.coeffPUtkplus1.2]),
    ("coeffF", l1 [b.coeffF.1, b.coeffF.2]), ("coeffG", l1 [b.coeffG.1, b.coeffG.2]),
    ("coeffLinCombB", s b.coeffLinCombB), ("coeffPUtaukB", s b.coeffPUtaukB),
    ("lbAcc", br b.lbAcc), ("ubAcc", br b.ubAcc), ("lbNonacc", br b.lbNonacc),
    ("ubNonacc", br b.ubNonacc)]

/-- A property `priv_reach_adaptive` assigns. -/
private def aux_assign (dops : DtypeOps 𝕋) (b : LinearSys.LinErrorBound 𝕋) (e : Json) :
    Except String (LinearSys.LinErrorBound 𝕋) := do
  -- the entry `[k][kIter]` of a list of lists
  let put := fun (l : List (List 𝕋)) => do
    pure (aux_put l (← natField e "k") (← natField e "kIter") zero (← aux_scalar dops e "value"))
  let putB := fun (l : List (List Bool)) => do
    pure (aux_put l (← natField e "k") (← natField e "kIter") false (← aux_bool e "value"))
  match ← strField e "field" with
  | "stepAcc" => pure { b with stepAcc := ← put b.stepAcc }
  | "seqNonacc" => pure { b with seqNonacc := ← put b.seqNonacc }
  | "idvPUtkplus1" => pure { b with idvPUtkplus1 := ← put b.idvPUtkplus1 }
  | "idvF" => pure { b with idvF := ← put b.idvF }
  | "idvG" => pure { b with idvG := ← put b.idvG }
  | "idvLinComb" => pure { b with idvLinComb := ← put b.idvLinComb }
  | "idvPUtauk" => pure { b with idvPUtauk := ← put b.idvPUtauk }
  | "boundAccOk" => pure { b with boundAccOk := ← putB b.boundAccOk }
  | "boundNonaccOk" => pure { b with boundNonaccOk := ← putB b.boundNonaccOk }
  -- the entry `[k]`, and the scalars
  | "stepRed" =>
    let v ← aux_scalar dops e "value"
    pure { b with stepRed := aux_set b.stepRed (← natField e "k") zero v }
  | "useApproxFun" => pure { b with useApproxFun := ← aux_bool e "value" }
  | "boundRedMax" => pure { b with boundRedMax := ← aux_scalar dops e "value" }
  | f => throw s!"linErrorBound: no property `{f}` to set"

/-- The method call of an event. -/
private def aux_method (dops : DtypeOps 𝕋) (e : Json) (m : String) :
    Except String (LinearSys.LinErrorBound.Event 𝕋) := do
  let nat := natField e
  let sc := aux_scalar dops e
  match m with
  | "nextBounds" => pure (.nextBounds (← sc "timeStep") (← sc "t") (← nat "k") (← nat "kIter"))
  | "accumulateErrors" => pure (.accumulateErrors (← nat "k") (← nat "kIter"))
  | "removeRedundantValues" => pure (.removeRedundantValues (← nat "k") (← nat "kIter"))
  | "fullErrors" => pure (.fullErrors (← nat "k"))
  | "checkErrors" =>
    pure (.checkErrors (← aux_scalars dops e "RoutError") (← aux_scalars dops e "RoutTpError"))
  -- `eAdt` square, `GU` with as many rows
  | "computeErrorBoundReduction" =>
    let dE ← parseMatDyn dops.readExact (← field e "eAdt")
    let dG ← parseMatDyn dops.readExact (← field e "GU")
    if hE : dE.r = dE.c ∧ dG.r = dE.r then
      let E : Mat 𝕋 dE.r dE.r := cast (congrArg (Mat 𝕋 dE.r) hE.1.symm) dE.M
      let G : Mat 𝕋 dE.r dG.c := cast (congrArg (fun r => Mat 𝕋 r dG.c) hE.2) dG.M
      pure (.computeErrorBoundReduction E G)
    else throw "linErrorBound: `eAdt` must be square and `GU` have as many rows"
  | "updateCoefficientsApproxFun" =>
    pure (.updateCoefficientsApproxFun (← nat "k") (← nat "kIter") (← aux_bool e "fullcomp"))
  | "updateBisection" =>
    pure (.updateBisection (← nat "k") (← nat "kIter") (← aux_bool e "isU") (← sc "timeStep"))
  | "estimateTimeStepSize" =>
    pure (.estimateTimeStepSize (← sc "t") (← nat "k") (← nat "kIter") (← aux_bool e "fullcomp")
      (← sc "timeStep") (← sc "maxTimeStep") (← aux_bool e "isU"))
  | m => throw s!"linErrorBound: no method `{m}`"

/-- What a method returns, for the wire. -/
private def aux_showOutput (dops : DtypeOps 𝕋) : LinearSys.LinErrorBound.Output 𝕋 → Json
  | .none => Json.null
  | .errors c tp => Json.arr #[aux_showScalar dops c, aux_showScalar dops tp]
  | .checks res ok => Json.mkObj [("res", Json.bool res), ("internalOk", Json.bool ok)]
  | .timeStep Δt => aux_showScalar dops Δt

/-- One event: the object after it and its output; `none` where CORA raises an error. -/
private def aux_event (dops : DtypeOps 𝕋) (b : LinearSys.LinErrorBound 𝕋) (e : Json) :
    Except String (Option (LinearSys.LinErrorBound 𝕋 × Json)) := do
  match ← strField e "m" with
  | "set" => pure (some (← aux_assign dops b e, Json.null))
  | m =>
    let r := LinearSys.linErrorBoundFloat aux_p b (← aux_method dops e m)
    pure (r.map fun (b', o) => (b', aux_showOutput dops o))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.linErrorBound`: the replay of the events on the object of `emax` and `tFinal`. -/
def handleLinErrorBound (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "linErrorBound" req ["emax", "tFinal", "events"]
  if dops.guaranteed then
    throw s!"linErrorBound: not served at the guaranteed dtype `{dops.label}`: the methods \
      branch on rounded values; use dtype `nearest`"
  -- the constructor, then the events until one fails
  let init := LinearSys.linErrorBoundInitFloat (← aux_scalar dops req "emax")
    (← aux_scalar dops req "tFinal")
  let some b0 := init
    | pure [("failed", Json.bool true), ("outputs", Json.arr #[]), ("state", Json.null)]
  let mut b := b0
  let mut outs : Array Json := #[]
  for e in (← arrField req "events") do
    match ← aux_event dops b e with
    | some (b', o) =>
      b := b'
      outs := outs.push o
    | none =>
      return [("failed", Json.bool true),
        ("outputs", Json.arr (outs.push (Json.mkObj [("failed", Json.bool true)]))),
        ("state", aux_showState dops b)]
  pure [("failed", Json.bool false), ("outputs", Json.arr outs), ("state", aux_showState dops b)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
