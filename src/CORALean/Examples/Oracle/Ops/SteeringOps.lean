import CORALean.ContDynamics.LinearSys.Krylov.Operations.BalanceScaleFloat
import CORALean.ContDynamics.LinearSys.Krylov.Theorems.ScaledSystemFloatExact
import CORALean.ContDynamics.LinearSys.MatExp.Operations.SuggestExpmFloat
import CORALean.ContDynamics.Reach.Theorems.HorizonStepCovers
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# The ops whose values only steer: CORA.cpp's choices before a proven computation

`linearSys.balanceScale` (`Krylov.balanceScaleFloat`: any diagonal scaling is sound,
`LinearSys.IsTrajectory.diagScaling`), `linearSys.scaledSystem` (`Krylov.scaledSystemFloat`: the
data in the scaled states, exact, `Krylov.scaledSystemFloat_exact`), `linearSys.suggestExpm`
(`MatExp.suggestExpmFloat`: a proposal for the zonotope verification, sound for any,
`verifyZonotopeRunFloat_sound`) and
`global.horizonStep` (`Reach.horizonStep`, `Reach.horizonStep_covers`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* response fields or an error message
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The matrix `name` of the request as its rows, of `n` columns where `n` is given. -/
private def aux_rows (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : Option ℕ) :
    Except String (Array (Array 𝕋)) := do
  let d ← parseMatDyn dops.readExact (← field req name)
  if n.any (d.c ≠ ·) then throw s!"`{name}` needs {n.getD 0} columns"
  pure ((List.finRange d.r).toArray.map fun i => (List.finRange d.c).toArray.map (d.M i))

/-- Refuses a guaranteed dtype: the values are CORA.cpp's roundings to nearest. -/
private def aux_nearestOnly (dops : DtypeOps 𝕋) (op : String) : Except String Unit :=
  if dops.guaranteed then
    throw s!"{op}: not served at the guaranteed dtype `{dops.label}`: CORA.cpp rounds to nearest; \
      use dtype `nearest`"
  else pure ()


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `linearSys.balanceScale`: `Krylov.balanceScaleFloat`, the exponents of the diagonal scaling. -/
def handleBalanceScale (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "balanceScale" req ["A", "vectors", "C", "horizon"]
  aux_nearestOnly dops "balanceScale"
  let A ← aux_rows dops req "A" none
  if A.any (·.size ≠ A.size) then throw "balanceScale: `A` must be square"
  let vectors ← aux_rows dops req "vectors" (some A.size)
  let C ← aux_rows dops req "C" (some A.size)
  let horizon ← dops.readExact "horizon" (← scalarField req "horizon")
  let e := Krylov.balanceScaleFloat A vectors C horizon
  pure [("exponents", Json.arr (e.map fun k => Json.num (Lean.JsonNumber.fromInt k)))]

/-- `linearSys.scaledSystem`: `Krylov.scaledSystemFloat` at the exponents of the request: `exact`,
and if so the matrix, the start vectors and the rows in the states `S⁻¹ x`. -/
def handleScaledSystem (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "scaledSystem" req ["A", "vectors", "C", "exponents"]
  let A ← aux_rows dops req "A" none
  let n := A.size
  if A.any (·.size ≠ n) then throw "scaledSystem: `A` must be square"
  let V ← aux_rows dops req "vectors" (some n)
  let C ← aux_rows dops req "C" (some n)
  let e ← (← (← field req "exponents").getArr?).mapM (·.getInt?)
  if e.size ≠ n then throw "scaledSystem: one exponent per state"
  if e.any (·.natAbs > 1000) then throw "scaledSystem: an exponent is out of range"
  let entry := fun (M : Array (Array 𝕋)) (i j : ℕ) => (M.getD i #[]).getD j FloatOps.zero
  match Krylov.scaledSystemFloat (n := n) (k := V.size) (q := C.size) (fun i j => entry A i j)
      (fun i j => entry V i j) (fun i j => entry C i j) (fun i => e.getD i 0) with
  | none => pure [("exact", Json.bool false)]
  | some (A', V', C', _) =>
    pure [("exact", Json.bool true), ("A", printMat dops.showExact A'),
      ("vectors", printMat dops.showExact V'), ("C", printMat dops.showExact C')]

/-- `linearSys.suggestExpm`: `MatExp.suggestExpmFloat` of the square matrix `M`. -/
def handleSuggestExpm (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "suggestExpm" req ["M"]
  aux_nearestOnly dops "suggestExpm"
  let M ← aux_rows dops req "M" none
  let n := M.size
  if M.any (·.size ≠ n) then throw "suggestExpm: `M` must be square"
  let E := MatExp.suggestExpmFloat M
  pure [("E", printMat dops.showExact fun i j : Fin n => (E.getD i #[]).getD j FloatOps.zero)]

/-- `global.horizonStep`: `Reach.horizonStep`, the step size and the count of the steps. -/
def handleHorizonStep (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "horizonStep" req ["timeStep", "tStart", "tFinal"]
  let read := fun name => do
    let x ← dops.readExact name (← scalarField req name)
    if ToRat.isNaN x then throw s!"horizonStep: `{name}` is not a number"
    pure (ToRat.toRat x)
  let tStart ← if (fieldOpt req "tStart").isSome then read "tStart" else pure 0
  let (h, n) := Reach.horizonStep (← read "timeStep") tStart (← read "tFinal")
  -- a double, so it is its own nearest one
  let d := nearestDyadic h
  pure [("timeStep", Json.str (showExactDyadic ⟨d.mantissa, d.exponent⟩)),
    ("steps", Json.num (n : Nat))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
