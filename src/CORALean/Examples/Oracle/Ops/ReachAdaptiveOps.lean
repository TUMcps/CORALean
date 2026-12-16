import CORALean.ContDynamics.LinearSys.Operations.ReachAdaptiveTuningFloat
import CORALean.Examples.Oracle.Ops.OpCommon

/-!
# `linearSys.reachAdaptive`: CORA.cpp's adaptive reachability, run after run

`LinearSys.reachAdaptiveTuningFloat` on the `runs` in order (`error`, `verify`, `specTimes`), the
cache of `A` and the save data carried from run to run as a verification carries them; a run that
raises ends the replay. A matrix is `{"rows", "cols", "data"}` row by row; `C` may be `null`.
`expm` is `e^{A dt}` per step size `dt` and `weights` libm's weights of the correction matrices
(`i = 2, 3, ...`), both CORA.cpp's inputs. A scalar is `"m*2^e"`, `null` for NaN, `"inf"` or
`"-inf"`. At `nearest` only: the algorithm branches on rounded values.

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

/-- A list of scalars of the wire. -/
private def aux_readScalars (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (Array 𝕋) := do
  match j.getArr? with
  | .ok a => a.mapM (aux_readScalar dops name)
  | .error _ => throw s!"`{name}` must be an array"

/-- Scalars for the wire. -/
private def aux_showScalars (dops : DtypeOps 𝕋) (xs : Array 𝕋) : Json :=
  Json.arr (xs.map (aux_showScalar dops))

/-- A matrix of the wire, `{"rows", "cols", "data"}`. -/
private def aux_readDense (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (LinearSys.Dense 𝕋) := do
  let r ← natField j "rows"
  let c ← natField j "cols"
  let d ← aux_readScalars dops name (← field j "data")
  if d.size ≠ r * c then throw s!"`{name}`: {r} rows and {c} columns need {r * c} entries"
  pure ⟨r, c, d⟩

/-- A matrix for the wire. -/
private def aux_showDense (dops : DtypeOps 𝕋) (M : LinearSys.Dense 𝕋) : Json :=
  Json.mkObj [("rows", Lean.toJson M.r), ("cols", Lean.toJson M.c),
    ("data", aux_showScalars dops M.d)]

/-- An output set for the wire, `null` for none. -/
private def aux_showZono (dops : DtypeOps 𝕋) : Option (LinearSys.RowZonotope 𝕋) → Json
  | some Z => Json.mkObj [("c", aux_showScalars dops Z.c), ("G", aux_showDense dops Z.G)]
  | none => Json.null

/-- The output sets of a run for the wire. -/
private def aux_showResult (dops : DtypeOps 𝕋) (R : LinearSys.AdaptiveResult 𝕋) : Json :=
  Json.mkObj [("raised", Json.null),
    ("timeInterval", Json.arr (R.timeInterval.map (aux_showZono dops))),
    ("timeIntervalError", aux_showScalars dops R.timeIntervalError),
    ("timePoint", Json.arr (R.timePoint.map (aux_showZono dops))),
    ("timePointError", aux_showScalars dops R.timePointError),
    ("time", aux_showScalars dops R.time), ("timeStep", aux_showScalars dops R.timeStep),
    ("budget", aux_showScalars dops R.budget), ("internalOk", Json.bool R.internalOk)]

/-- The unverified times of a run: per specification a list of `[lower, upper]`. -/
private def aux_readTimes (dops : DtypeOps 𝕋) (j : Json) : Except String (List (List (𝕋 × 𝕋))) := do
  let specs ← match j.getArr? with
    | .ok a => pure a.toList
    | .error _ => throw "`specTimes` must be an array"
  specs.mapM fun spec => do
    let ivs ← match spec.getArr? with
      | .ok a => pure a.toList
      | .error _ => throw "`specTimes`: a specification's times must be an array"
    ivs.mapM fun iv => do
      let b ← aux_readScalars dops "specTimes" iv
      if b.size ≠ 2 then throw "`specTimes`: an interval is [lower, upper]"
      pure (b.getD 0 zero, b.getD 1 zero)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.reachAdaptive`: the runs on one cache and one save data, until one raises. -/
@[noinline, nospecialize]
def handleReachAdaptive (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "reachAdaptive" req
    ["A", "GU", "u", "C", "R0c", "R0G", "tFinal", "expm", "weights", "runs"]
  if dops.guaranteed then
    throw s!"reachAdaptive: not served at the guaranteed dtype `{dops.label}`: the algorithm \
      branches on rounded values; use dtype `nearest`"
  -- the problem
  let A ← aux_readDense dops "A" (← field req "A")
  let C ← match ← field req "C" with
    | Json.null => pure none
    | j => some <$> aux_readDense dops "C" j
  let expm ← (← arrField req "expm").toList.mapM fun e => do
    pure (← aux_readScalar dops "dt" (← field e "dt"), ← aux_readDense dops "E" (← field e "E"))
  let P : LinearSys.AdaptiveProblem 𝕋 := {
    GU := ← aux_readDense dops "GU" (← field req "GU")
    u := ← aux_readDense dops "u" (← field req "u")
    C, R0 := ⟨← aux_readScalars dops "R0c" (← field req "R0c"),
      ← aux_readDense dops "R0G" (← field req "R0G")⟩
    tFinal := ← aux_readScalar dops "tFinal" (← field req "tFinal"), expm
    weights := ← aux_readScalars dops "weights" (← field req "weights") }
  if A.r ≠ A.c || P.GU.r ≠ A.r || P.u.r ≠ A.r || P.u.c ≠ 1 || P.R0.c.size ≠ A.r ||
      P.R0.G.c ≠ A.r then
    throw "reachAdaptive: A (n, n), GU (n, mU), u (n, 1), R0c (n) and R0G (m, n) must fit"
  -- the runs, the cache and the save data carried along
  let mut T : LinearSys.TaylorCache 𝕋 := ⟨A, #[A], none, #[]⟩
  let mut S : LinearSys.AdaptiveSave 𝕋 := ⟨#[], none⟩
  let mut outs : Array Json := #[]
  for run in ← arrField req "runs" do
    let verify ← match (← field run "verify").getBool? with
      | .ok b => pure b
      | .error _ => throw "`verify` must be a Boolean"
    let times ← aux_readTimes dops (← field run "specTimes")
    let r := LinearSys.reachAdaptiveTuningFloat aux_p P times
      (← aux_readScalar dops "error" (← field run "error")) verify T S
    match r with
    | .ok (R, T', S') =>
      T := T'
      S := S'
      outs := outs.push (aux_showResult dops R)
    | .error msg =>
      outs := outs.push (Json.mkObj [("raised", Json.str msg)])
      break
  pure [("runs", Json.arr outs)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
