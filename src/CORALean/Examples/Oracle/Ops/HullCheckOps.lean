import CORALean.ContSet.HPolytope.Float.Operations.CheckDifference
import CORALean.ContSet.VPolytope.Float.Operations.CheckFar
import CORALean.ContSet.VPolytope.Float.Operations.CheckNear
import CORALean.ContSet.VPolytope.Float.Operations.CheckSeparated
import CORALean.ContSet.Ellipsoid.Float.Operations.CheckInsideRows
import CORALean.ContSet.VPolytope.Float.Operations.CheckSum
import CORALean.ContSet.Zonotope.Float.Operations.CheckHoldsPoints
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Ops.SetCodec
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# The checks of answers made of polytopes

CORA.cpp clips, sweeps and unites polygons with its own algorithms; the oracle checks the answer,
exactly over ℚ, with the witnesses the request carries. A union is a list of pieces, a piece a
list of vertices, a vertex a list of `n` scalars. Every op answers `{"value": true}` or
`{"value": false}` and runs the definition of the same name.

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

/-- The array `j`, or an error that names `name`. -/
private def aux_array (name : String) (j : Json) : Except String (List Json) :=
  match j with
  | Json.arr a => pure a.toList
  | _ => throw s!"`{name}` must be a list"

/-- The elements of the array in field `name`. -/
private def aux_field (j : Json) (name : String) : Except String (List Json) := do
  aux_array name (← field j name)

/-- A list of finite scalars. -/
private def aux_scalars (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (List ℚ) := do
  let o := Json.mkObj [(name, j)]
  if !finiteFields o [name] then throw s!"`{name}`: an exact check needs finite values"
  pure ((← readFloatScalars dops o name).toList.map ToRat.toRat)

/-- A point of `n` coordinates. -/
private def aux_point (dops : DtypeOps 𝕋) (name : String) (n : ℕ) (j : Json) :
    Except String (Fin n → ℚ) := do
  let a := (← aux_scalars dops name j).toArray
  if a.size ≠ n then throw s!"`{name}`: a point has {a.size} entries, expected {n}"
  pure fun i => a.getD i 0

/-- The pieces of the union in field `name`. -/
private def aux_union (dops : DtypeOps 𝕋) (req : Json) (name : String) (n : ℕ) :
    Except String (List (List (Fin n → ℚ))) := do
  (← aux_field req name).mapM fun piece => do
    (← aux_array name piece).mapM (aux_point dops name n)

/-- A list of lists of numbers. -/
private def aux_table (dops : DtypeOps 𝕋) (name : String) (j : Json) :
    Except String (List (List ℚ)) := do
  (← aux_array name j).mapM (aux_scalars dops name)

/-- The rows `[a, beta]` of a polytope, `n + 1` numbers each. -/
private def aux_rows (dops : DtypeOps 𝕋) (name : String) (n : ℕ) (j : Json) :
    Except String (List ((Fin n → ℚ) × ℚ)) := do
  (← aux_table dops name j).mapM fun row => do
    let a := row.toArray
    if a.size ≠ n + 1 then throw s!"`{name}`: a row has {a.size} entries, expected {n + 1}"
    pure (fun i => a.getD i 0, a.getD n 0)

/-- The tolerance or distance in field `name`. -/
private def aux_number (dops : DtypeOps 𝕋) (req : Json) (name : String) : Except String ℚ := do
  match ← aux_scalars dops name (Json.arr #[← field req name]) with
  | [x] => pure x
  | _ => throw s!"`{name}` must be a scalar"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The checks of unions of polytopes, shared by the classes that answer with them. -/
def handleHullCheckOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  -- every vertex of `R` plus every vertex of `S` in one piece of `P`
  | "checkSum" => some (do
    checkFields op req ["n", "tol", "R", "S", "P", "wit"]
    let n ← natField req "n"
    let wit ← (← aux_field req "wit").mapM fun perR => do
      (← aux_array "wit" perR).mapM fun e => do
        let w ← (← aux_field e "w").mapM (aux_table dops "w")
        pure ((← natField e "k"), w)
    valueBool (VPolytope.checkSum (← aux_number dops req "tol") (← aux_union dops req "R" n)
      (← aux_union dops req "S" n) (← aux_union dops req "P" n) wit))
  -- no piece of `R` reaches into a piece of `Q`
  | "checkSeparated" => some (do
    checkFields op req ["n", "tol", "R", "Q", "L"]
    let n ← natField req "n"
    let L ← (← aux_field req "L").mapM (aux_table dops "L")
    valueBool (VPolytope.checkSeparated (← aux_number dops req "tol") (← aux_union dops req "R" n)
      (← aux_union dops req "Q" n) L))
  -- every vertex of `P` within `d` of one piece of `Q`
  | "checkNear" => some (do
    checkFields op req ["n", "d", "P", "Q", "wit"]
    let n ← natField req "n"
    let wit ← (← aux_field req "wit").mapM fun e => do
      pure ((← natField e "k"), ← aux_table dops "w" (← field e "w"))
    valueBool (VPolytope.checkNear (← aux_number dops req "d") (← aux_union dops req "P" n)
      (← aux_union dops req "Q" n) wit))
  -- the point at least `d` from every piece of `Q`
  | "checkFar" => some (do
    checkFields op req ["n", "d", "v", "Q", "L"]
    let n ← natField req "n"
    let d ← aux_number dops req "d"
    if d < 0 then throw "`d` must not be negative"
    valueBool (VPolytope.checkFar d (← aux_point dops "v" n (← field req "v"))
      (← aux_union dops req "Q" n) (← aux_table dops "L" (← field req "L"))))
  -- every piece of a difference in `P` and beyond a row of `S`
  | "checkDifference" => some (do
    checkFields op req ["n", "tol", "M", "pieces", "P", "S", "wit"]
    let n ← natField req "n"
    let pieces ← (← aux_field req "pieces").mapM (aux_rows dops "pieces" n)
    let wit ← (← aux_field req "wit").mapM fun e => do
      pure (← aux_table dops "in" (← field e "in"), ← natField e "row",
        ← aux_scalars dops "out" (← field e "out"))
    valueBool (HPolytope.checkDifference (← aux_number dops req "tol") (← aux_number dops req "M")
      pieces (← aux_rows dops "P" n (← field req "P"))
      (← aux_rows dops "S" n (← field req "S")) wit))
  -- the points by their factors of a zonotope
  | "checkHoldsPoints" => some (do
    checkFields op req ["n", "tol", "c", "G", "points", "B"]
    let n ← natField req "n"
    let G ← (← aux_field req "G").mapM (aux_point dops "G" n)
    let points ← (← aux_field req "points").mapM (aux_point dops "points" n)
    valueBool (Zonotope.checkHoldsPoints (← aux_number dops req "tol")
      (← aux_point dops "c" n (← field req "c")) G points
      (← aux_table dops "B" (← field req "B"))))
  -- an ellipsoid by its support in every row
  | "checkInsideRows" => some (do
    checkFields op req ["n", "tol", "Q", "q", "R"]
    let n ← natField req "n"
    let Q ← (← aux_field req "Q").mapM (aux_point dops "Q" n)
    if Q.length ≠ n then throw s!"`Q` has {Q.length} rows, expected {n}"
    let M := Q.toArray
    valueBool (Ellipsoid.checkInsideRows (← aux_number dops req "tol")
      (fun i => M.getD i (fun _ => 0)) (← aux_point dops "q" n (← field req "q"))
      (← aux_rows dops "R" n (← field req "R"))))
  | _ => none

/-- The names of the checks. -/
def hullCheckOpNames : List String :=
  ["checkSum", "checkSeparated", "checkNear", "checkFar"].map ("polygon." ++ ·) ++
    ["polytope.checkDifference", "polytope.checkInsideRows", "zonotope.checkHoldsPoints"]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
