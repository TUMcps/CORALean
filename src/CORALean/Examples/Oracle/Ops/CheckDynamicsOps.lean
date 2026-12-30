import CORALean.ContDynamics.NonlinearSys.Operations.CheckTrajectory
import CORALean.ContDynamics.NonlinearSys.Operations.DynModelFloat
import CORALean.ContDynamics.LinearSysDT.Operations.CheckLeastSquares
import CORALean.ContDynamics.NonlinearSys.Operations.CheckInside
import CORALean.ContDynamics.NonlinearSys.Operations.CheckInvariant
import CORALean.Examples.Oracle.Ops.NonlinearSysOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars
import CORALean.HybridDynamics.Operations.CheckJump

/-!
# The ops that check a simulated trajectory and an identified model

CORA.cpp simulates with a Runge-Kutta method, which proves nothing. The oracle takes the states and
checks them: `global.checkTrajectory` against the proven reach sets of the start point,
`global.checkJump` against the guard and the reset, `global.checkInside` against a set of states
that a counterexample has to reach. `global.checkInvariant` checks a verdict `verified` on the
proven reach sets, and `global.checkLeastSquares` the predictions of an identified model. All answer
`{"value": true}` or `{"value": false}`, and each runs the definition of the same name, whose
theorem says what a `true` proves. Vectors are lists of scalars, matrices lists of rows.

## Inputs
* `dops` – dtype operations
* `op` – operation name
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The list of finite floats in field `name`, of `n` entries. -/
private def aux_floats (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Fin n → 𝕋) := do
  let _ ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  let a ← readFloatScalars dops j name
  if a.size ≠ n then throw s!"`{name}` has {a.size} entries, expected {n}"
  pure fun i => a.getD i FloatOps.zero

/-- The list of finite scalars in field `name` as rationals, of `n` entries. -/
private def aux_rats (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Fin n → ℚ) := do
  let a ← aux_floats dops j name n
  pure fun i => ToRat.toRat (a i)

/-- The rows of field `name`, each of `n` finite scalars, as rationals. -/
private def aux_rows (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Array (Fin n → ℚ)) := do
  let _ ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  let rows ← readFloatRows dops j name n
  pure (rows.map fun r => let a := r.map ToRat.toRat; fun i => a.getD i 0)

/-- The finite scalar in field `name`. -/
private def aux_scalar (dops : DtypeOps 𝕋) (j : Json) (name : String) : Except String 𝕋 := do
  let v ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  readFloatScalar dops name v


/-- The generators in field `name`, one per row, of `n` finite floats. -/
private def aux_generators (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Array (Fin n → 𝕋)) := do
  let _ ← field j name
  if !finiteFields j [name] then throw s!"`{name}`: an exact check needs finite values"
  let rows ← readFloatRows dops j name n
  pure (rows.map fun r => fun i => r.getD i FloatOps.zero)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `global.checkTrajectory`, `global.checkLeastSquares` and `global.checkJump`. -/
@[noinline, nospecialize]
def handleSimulationCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "checkTrajectory" => some (do
    checkFields op req ["n", "m", "f", "p", "taylorTerms", "zonotopeOrder", "steps", "tol", "x0",
      "segments"]
    let n ← natField req "n"
    let m ← natField req "m"
    let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
    if h : fs.size = n then
      -- the start point and the segments, finite floats
      let x0 ← aux_floats dops req "x0" n
      let segs ← (← arrField req "segments").toList.mapM fun s => do
        checkFields op s ["dt", "u", "x", "restart"]
        let restart ← match fieldOpt s "restart" with
          | none | some Json.null => pure none
          | some _ => some <$> aux_floats dops s "restart" n
        pure ({ Δt := ← aux_scalar dops s "dt", u := ← aux_floats dops s "u" m,
                x := ← aux_floats dops s "x" n,
                restart := restart } : NonlinearSys.TrajSegment 𝕋 n m)
      -- the model of the trees, as the reach ops build it, and the check
      let fm := NonlinearSys.dynModelFloat (← natField req "p") n m fun i => fs[i.val]'(h ▸ i.isLt)
      -- `none`: a step of the reach failed
      match fm.checkTrajectory .lin (← natField req "taylorTerms")
          (← natField req "zonotopeOrder") (← natField req "steps")
          (ToRat.toRat (← aux_scalar dops req "tol")) (Zonotope.point x0) segs with
      | some b => valueBool b
      | none => throw "checkTrajectory: a step of the reach failed (a smaller step may succeed, \
          or a box of the run left the domain of the dynamics)"
    else throw s!"`f` has {fs.size} components, expected n = {n}")
  -- the predictions `P` of an identified model on the regressors `X`
  | "checkLeastSquares" => some (do
    checkFields op req ["n", "nOut", "X", "Y", "P", "tol"]
    let r ← natField req "n"
    let q ← natField req "nOut"
    let X ← aux_rows dops req "X" r
    let Y ← aux_rows dops req "Y" q
    if Y.size ≠ X.size then throw s!"`Y` has {Y.size} rows, expected {X.size}"
    let P ← aux_rows dops req "P" q
    if P.size ≠ X.size then throw s!"`P` has {P.size} rows, expected {X.size}"
    let tol ← aux_scalar dops req "tol"
    valueBool (LinearSysDT.checkLeastSquares (ToRat.toRat tol)
      (fun k : Fin X.size => X[k]) (fun k : Fin X.size => Y.getD k (fun _ => 0))
      (fun k : Fin X.size => P.getD k (fun _ => 0))))
  -- a state inside a polytope with the margin of its error
  | "checkInside" => some (do
    checkFields op req ["n", "C", "d", "x", "tol"]
    let n ← natField req "n"
    let C ← aux_rows dops req "C" n
    let tol ← aux_scalar dops req "tol"
    valueBool (NonlinearSys.checkInside (ToRat.toRat tol) (fun i : Fin C.size => C[i])
      (← aux_rats dops req "d" C.size) (← aux_rats dops req "x" n)))
  -- the verdict `verified` on the proven reach sets
  | "checkInvariant" => some (do
    checkFields op req ["n", "m", "f", "p", "taylorTerms", "zonotopeOrder", "timeStep", "steps",
      "c", "G", "uc", "uG", "C", "d"]
    let n ← natField req "n"
    let m ← natField req "m"
    let fs ← (← arrField req "f").mapM (parseDynExpr dops n m)
    if h : fs.size = n then
      -- the start set and the input set as center and rows of generators, finite floats
      let c ← aux_floats dops req "c" n
      let uc ← aux_floats dops req "uc" m
      let G ← aux_generators dops req "G" n
      let uG ← aux_generators dops req "uG" m
      let C ← aux_rows dops req "C" n
      let d ← aux_rats dops req "d" C.size
      let Δt ← aux_scalar dops req "timeStep"
      let N ← natField req "steps"
      -- the model of the trees and the check over `steps` steps
      let fm := NonlinearSys.dynModelFloat (← natField req "p") n m fun i => fs[i.val]'(h ▸ i.isLt)
      let params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 m)) ℚ :=
        { X₀ := ⟨G.size, c, fun k => G[k], Interval.origin n⟩
          U := ⟨uG.size, uc, fun k => uG[k], Interval.origin m⟩
          tStart := 0, tFinal := (N : ℚ) * ToRat.toRat Δt }
      let η ← natField req "taylorTerms"
      let ρ ← natField req "zonotopeOrder"
      match fm.checkInvariant .lin params { Δt := Δt, η := η, ρ := ρ } (fun i : Fin C.size => C[i])
          d with
      | some b => valueBool b
      | none => throw "checkInvariant: a step of the reach failed"
    else throw s!"`f` has {fs.size} components, expected n = {n}")
  | "checkJump" => some (do
    checkFields op req ["n", "nAfter", "C", "d", "Ce", "de", "A", "c", "x", "y", "tol"]
    -- the guard and the reset, then the two states
    let n ← natField req "n"
    let l ← natField req "nAfter"
    let C ← aux_rows dops req "C" n
    let Ce ← aux_rows dops req "Ce" n
    let A ← aux_rows dops req "A" n
    if A.size ≠ l then throw s!"`A` has {A.size} rows, expected {l}"
    let tol ← aux_scalar dops req "tol"
    valueBool (HybridAutomaton.checkJump (ToRat.toRat tol)
      (fun i : Fin C.size => C[i]) (← aux_rats dops req "d" C.size)
      (fun i : Fin Ce.size => Ce[i]) (← aux_rats dops req "de" Ce.size)
      (fun i : Fin l => A.getD i (fun _ => 0)) (← aux_rats dops req "c" l)
      (← aux_rats dops req "x" n) (← aux_rats dops req "y" l)))
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
