import CORALean.ContSet.Ellipsoid.Float.Operations.ContainsExact
import CORALean.ContSet.Ellipsoid.Float.Operations.ContainsWeighted
import CORALean.ContSet.Ellipsoid.Float.Operations.IsBadDirExact
import CORALean.ContSet.Ellipsoid.Float.Operations.MeetsShifted
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# Oracle ops: verdicts on ellipsoids that exact arithmetic proves

`containsExact`, `isIntersectingExact` and `isBadDirExact` of `ellipsoid.`. The operands are read as
the rationals they are, an ellipsoid as `{"n", "Q", "q"}` with `Q` row by row. The set of
`containsExact` is a point `{"c"}`, a zonotope `{"c", "G"}` with its generators row by row, a box
`{"inf", "sup"}` or an ellipsoid `{"c", "Q"}`.

## Inputs
* none

## Output
* the names of the ops, which `handleEllipsoidVerdictOp` serves
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The list of finite scalars in field `name` as a vector of `n` rationals. -/
private def aux_vec (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Fin n → ℚ) := do
  let v ← readFloatScalars dops j name
  if v.size ≠ n then throw s!"`{name}` has {v.size} entries, expected {n}"
  if !finiteFields j [name] then throw s!"`{name}`: an exact verdict needs finite values"
  let a := v.map ToRat.toRat
  pure fun i => a.getD i 0

/-- The rows of field `name`, each of `n` rationals. -/
private def aux_rows (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Array (Fin n → ℚ)) := do
  let rows ← readFloatRows dops j name n
  if !finiteFields j [name] then throw s!"`{name}`: an exact verdict needs finite values"
  pure (rows.map fun r => let a := r.map ToRat.toRat; fun i => a.getD i 0)

/-- The shape matrix of `j` in field `name`. -/
private def aux_shape (dops : DtypeOps 𝕋) (j : Json) (name : String) (n : ℕ) :
    Except String (Matrix (Fin n) (Fin n) ℚ) := do
  let rows ← aux_rows dops j name n
  if rows.size ≠ n then throw s!"`{name}` has {rows.size} rows, expected {n}"
  pure fun i => rows.getD i 0

/-- The tolerance of the request. -/
private def aux_tol (dops : DtypeOps 𝕋) (req : Json) : Except String ℚ := do
  ToRat.toRat <$> readFloatScalar dops "tol" (← field req "tol")

/-- `ellipsoid.containsExact`: whether `E` holds the set `S` (`Ellipsoid.containsExact`); with
`weights` of the offset and the generators by those (`Ellipsoid.containsWeighted`). -/
private def aux_containsExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "containsExact" req ["E", "S", "tol", "weights"]
  let E ← field req "E"
  let n ← natField E "n"
  let Q ← aux_shape dops E "Q" n
  let q ← aux_vec dops E "q" n
  let tol ← aux_tol dops req
  let S ← field req "S"
  -- the center and the generators; a box by its middle and its half widths
  let (c, gs) ← if (fieldOpt S "inf").isSome then do
      let lo ← aux_vec dops S "inf" n
      let hi ← aux_vec dops S "sup" n
      pure ((fun i => (lo i + hi i) / 2 : Fin n → ℚ),
        (List.finRange n).map fun j => (Pi.single j ((hi j - lo j) / 2) : Fin n → ℚ))
    else do pure (← aux_vec dops S "c" n, (← aux_rows dops S "G" n).toList)
  match fieldOpt req "weights" with
  | none =>
    let M ← if (fieldOpt S "Q").isSome then some <$> aux_shape dops S "Q" n else pure none
    valueBool (Ellipsoid.containsExact tol Q M (c - q) gs)
  | some _ =>
    let w ← aux_vec dops req "weights" (gs.length + 1)
    valueBool (Ellipsoid.containsWeighted tol Q (((c - q) :: gs).zip (List.ofFn w)))

/-- `ellipsoid.isIntersectingExact`: whether `E` and `E2` meet, `false` only if they are proved
apart by more than `tol` (`Ellipsoid.meetsShifted`). -/
private def aux_isIntersectingExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isIntersectingExact" req ["E", "E2", "tol"]
  let E ← field req "E"
  let E2 ← field req "E2"
  let n ← natField E "n"
  let d := (← aux_vec dops E2 "q" n) - (← aux_vec dops E "q" n)
  valueBool (Ellipsoid.meetsShifted (← aux_tol dops req) (← aux_shape dops E "Q" n)
    (← aux_shape dops E2 "Q" n) d)

/-- `ellipsoid.isBadDirExact`: whether the direction `l` is proved bad for the difference of the
ellipsoids `E` and `E2` (`Ellipsoid.isBadDirExact`). -/
private def aux_isBadDirExact (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "isBadDirExact" req ["E", "E2", "l", "tol"]
  let E ← field req "E"
  let n ← natField E "n"
  valueBool (Ellipsoid.isBadDirExact (← aux_tol dops req) (← aux_shape dops E "Q" n)
    (← aux_shape dops (← field req "E2") "Q" n) (← aux_vec dops req "l" n))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The ops of this file, their names without the class prefix. -/
def ellipsoidVerdictOpNames : List String :=
  ["containsExact", "isBadDirExact", "isIntersectingExact"]

/-- `op` of `ellipsoid.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handleEllipsoidVerdictOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "containsExact" => some (aux_containsExact dops req)
  | "isBadDirExact" => some (aux_isBadDirExact dops req)
  | "isIntersectingExact" => some (aux_isIntersectingExact dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
