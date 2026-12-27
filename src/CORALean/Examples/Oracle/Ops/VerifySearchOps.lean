import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeInitErrorFloat
import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeRefineFloat
import CORALean.ContDynamics.LinearSys.Operations.VerifyZonotopeWitnessesFloat
import CORALean.Examples.Oracle.Ops.LinearSysOps
import CORALean.Global.LinProg.Certify.Operations.SolveIndexedCertify

/-!
# The search of the zonotope verification: what CORA.cpp chooses between its proven passes

`linearSys.verifyZonotopeInitError` (`LinearSys.verifyZonotopeInitErrorFloat`),
`linearSys.verifyZonotopeRefine` (`LinearSys.verifyZonotopeRefineFloat`) and
`linearSys.verifyZonotopeWitnesses` (`LinearSys.verifyZonotopeWitnessesFloat`) are the steps of the
search, `linearSys.verifyZonotopeDistance` its distances one by one, with `certify` the bounds of
every program's value (`IndexedProgram.certify_encloses`). They run CORA.cpp's solver and roundings,
so at `nearest` only; the verdict is that of `linearSys.verifyZonotopeRun`, sound for any choice.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A scalar field. -/
private def aux_scalar (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String 𝕋 := do
  readFloatScalar dops name (← field req name)

/-- An output set `{c, G, r}`, `G` a list of generators. -/
private def aux_set (dops : DtypeOps 𝕋) (q : Nat) (j : Json) :
    Except String (LinearSys.VerifyZono 𝕋 q) := do
  let G ← (← arrField j "G").toList.mapM (parseVecFixed dops.readExact q)
  pure { c := ← parseVecFixed dops.readExact q (← field j "c"), G,
         r := ← parseVecFixed dops.readExact q (← field j "r") }

/-- Per specification its stretches `[from, to]` of cells. -/
private def aux_cells (req : Json) (name : String) : Except String (List (List (ℕ × ℕ))) := do
  (← arrField req name).toList.mapM fun U => match U.getArr? with
    | .error _ => throw s!"`{name}` must be a list of stretches per specification"
    | .ok a => a.toList.mapM fun p => match p.getArr? with
      | .ok #[a, b] => match a.getNat?, b.getNat? with
        | .ok a, .ok b => pure (a, b)
        | _, _ => throw s!"a stretch of `{name}` must be two naturals"
      | _ => throw s!"a stretch of `{name}` must be `[from, to]`"

/-- A step `{start, width, error, set}`, `set` `null` where it was skipped. -/
private def aux_step (dops : DtypeOps 𝕋) (q : Nat) (j : Json) :
    Except String (LinearSys.AdaptiveSoundStep 𝕋 q) := do
  let sets ← match fieldOpt j "set" with
    | none | some Json.null => pure none
    | some s => do
      let Y ← aux_set dops q s
      pure (some (Y, Y))
  let error ← aux_scalar dops j "error"
  -- the search reads neither the step size nor the budget nor the set at the end
  pure { start := ← natField j "start", width := ← natField j "width", Δt := FloatOps.zero,
         budget := FloatOps.zero, error, errorEnd := error, sets }

/-- A program's value by the solver with its checked bounds. -/
private def aux_program {ι : Type} (dops : DtypeOps 𝕋) (name : String) (P : IndexedProgram 𝕋 ι) :
    Except String Json := do
  let r ← P.solve
  let q ← P.certify
  pure (Json.mkObj [("name", Json.str name),
    ("value", if r.status = .optimal then showFloatScalar dops r.fval else Json.null),
    ("lower", showCertified dops q.lower), ("upper", showCertified dops q.upper),
    ("empty", Json.bool q.empty)])


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.verifyZonotopeDistance`: the distances of a set to one specification, its rows with
unit normals; with `certify` also every program with the bounds of its value. -/
def handleVerifyZonotopeDistance (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyZonotopeDistance" req ["set", "q", "spec", "rho", "certify"]
  dops.requireNearestSolver "verifyZonotopeDistance"
  let q ← natField req "q"
  let Z ← aux_set dops q (← field req "set")
  let ρ ← aux_scalar dops req "rho"
  let specs ← parseVerifySpecs dops q (Json.arr #[← field req "spec"])
  let (safe, unsafeSets) := LinearSys.verifyPolytopesFloat specs
  let some P := (safe ++ unsafeSets).head? | throw "verifyZonotopeDistance: no specification"
  let show' := fun d : Option 𝕋 => (d.map (showFloatScalar dops)).getD Json.null
  let values := [("containment", showFloatScalar dops (LinearSys.verifyContainmentFloat Z P)),
    ("innerExcess", show' (← LinearSys.verifyInnerExcessFloat Z ρ P)),
    ("innerGap", show' (← LinearSys.verifyInnerGapFloat Z ρ P)),
    ("meets", Json.bool (← LinearSys.verifyMeetsFloat Z P)),
    ("hullLength", show' (← LinearSys.verifyHullLengthFloat Z P))]
  if !(← certifyField req) then return values
  -- the programs behind the values, each checked
  let reach ← P.rows.mapM fun ab =>
    aux_program dops "reach" (LinearSys.verifyReachProgramFloat Z ρ ab.1)
  let gap ← aux_program dops "gap" (LinearSys.verifyGapProgramFloat Z ρ P)
  let hull ← (List.finRange q).mapM fun d => [FloatOps.one, FloatOps.neg FloatOps.one].mapM fun s =>
    aux_program dops "hull" (LinearSys.verifyHullProgramFloat Z P d s)
  pure (values ++ [("programs", Json.arr (reach ++ [gap] ++ hull.flatten).toArray)])

/-- `linearSys.verifyZonotopeRefine`: the distances of a pass and what follows from them. -/
def handleVerifyZonotopeRefine (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyZonotopeRefine" req
    ["q", "specs", "steps", "asked", "open", "error", "factors"]
  dops.requireNearestSolver "verifyZonotopeRefine"
  let q ← natField req "q"
  let specs ← parseVerifySpecs dops q (← field req "specs")
  let steps ← (← arrField req "steps").toList.mapM (aux_step dops q)
  let (D, choice) ← LinearSys.verifyZonotopeRefineFloat specs steps (← aux_cells req "asked")
    (← aux_cells req "open") (← aux_scalar dops req "error") (← natField req "factors")
  let step := fun j : Option ℕ => (j.map Lean.toJson).getD Json.null
  let distance := fun (d : 𝕋) (j : Option ℕ) => Json.mkObj [("value", showFloatScalar dops d),
    ("step", step j)]
  pure [("go", distance D.go D.stepGo), ("gi", distance D.gi D.stepGi),
    ("fo", distance D.fo D.stepFo), ("fi", distance D.fi D.stepFi),
    match choice with
    | .witness spec j furthest => ("witness", Json.mkObj [("spec", Lean.toJson spec),
        ("step", Lean.toJson j), ("furthest", step furthest)])
    | .next e => ("next", showFloatScalar dops e)
    | .spent => ("spent", Json.bool true)
    | .failed => ("failed", Json.bool true)]

/-- A system of the zonotope verification: `A`, the initial set and the input set. -/
private def aux_matrix (dops : DtypeOps 𝕋) (req : Json) : Except String (Σ n, Mat 𝕋 n n) := do
  let d ← parseMatDyn dops.readExact (← field req "A")
  if h : d.r = d.c then pure ⟨d.r, cast (congrArg (Mat 𝕋 d.r) h.symm) d.M⟩
  else throw s!"`A` must be square, not {d.r}×{d.c}"

/-- `linearSys.verifyZonotopeWitnesses`: the candidates of a violation in the step `[t0, t1]`. -/
def handleVerifyZonotopeWitnesses (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyZonotopeWitnesses" req
    ["A", "x0", "G0", "B", "uc", "GU", "C", "spec", "t0", "t1", "tFinal"]
  dops.requireNearestSolver "verifyZonotopeWitnesses"
  let ⟨n, A⟩ ← aux_matrix dops req
  let x0 ← parseVecFixed dops.readExact n (← field req "x0")
  let G0 ← parseMatRowsFixed dops.readExact n (← field req "G0")
  let inp ← parseVerifyZonoInput dops n req
  let C ← parseMatColsFixed dops.readExact n (← field req "C")
  let [S] ← parseVerifySpecs dops C.1 (Json.arr #[← field req "spec"])
    | throw "verifyZonotopeWitnesses: one specification"
  let ws ← LinearSys.verifyZonotopeWitnessesFloat A x0 G0.2 inp.2.1 inp.2.2.1 inp.2.2.2.2 C.2 S
    (← aux_scalar dops req "t0") (← aux_scalar dops req "t1") (← aux_scalar dops req "tFinal")
  pure [("witnesses", Json.arr (ws.map fun w => Json.mkObj [("t", showFloatScalar dops w.1),
    ("b", printVec dops.showExact w.2.1), ("beta", printVec dops.showExact w.2.2)]).toArray)]

/-- `linearSys.verifyZonotopeInitError`: the first error bound, `null` without a positive one. -/
def handleVerifyZonotopeInitError (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "verifyZonotopeInitError" req ["A", "x0", "G0", "C", "specs", "tFinal"]
  dops.requireNearestSolver "verifyZonotopeInitError"
  let ⟨n, A⟩ ← aux_matrix dops req
  let x0 ← parseVecFixed dops.readExact n (← field req "x0")
  let G0 ← parseMatRowsFixed dops.readExact n (← field req "G0")
  let C ← parseMatColsFixed dops.readExact n (← field req "C")
  let specs ← parseVerifySpecs dops C.1 (← field req "specs")
  let tFinal ← aux_scalar dops req "tFinal"
  let e := LinearSys.verifyZonotopeInitErrorFloat A C.2 x0 G0.2 specs tFinal
  pure [("error", (e.map (showFloatScalar dops)).getD Json.null)]

/-- Every op of this file, without the `linearSys.` prefix. -/
def verifySearchOpNames : List String :=
  [ "verifyZonotopeDistance", "verifyZonotopeRefine", "verifyZonotopeWitnesses",
    "verifyZonotopeInitError" ]

/-- `op` of `linearSys.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleVerifySearchOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "verifyZonotopeDistance" => some (handleVerifyZonotopeDistance dops req)
  | "verifyZonotopeRefine" => some (handleVerifyZonotopeRefine dops req)
  | "verifyZonotopeWitnesses" => some (handleVerifyZonotopeWitnesses dops req)
  | "verifyZonotopeInitError" => some (handleVerifyZonotopeInitError dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
