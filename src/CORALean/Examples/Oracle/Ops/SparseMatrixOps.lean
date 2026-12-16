import CORALean.Global.SparseMatrixFloat
import CORALean.Examples.Oracle.Ops.WireScalars

/-!
# `sparseMatrix.ops`: CORA.cpp's sparse matrix

`SparseMatrixData` of `Global/SparseMatrixFloat.lean` for the coordinates `i`, `j` and values `v`
of a matrix of `rows` by `cols` (`"x"`, `"u"` optional vectors, at `nearest` only). The reply
holds the compressed rows (`rowStart`, `columns`, `values`), the `dense` matrix row by row, the
products `matvec` and `matvecDown` with `x`, the `transpose`, the matrix `augmented` by the
column `u` and the `quadBoundUp` (both of a square matrix, `u` of its size).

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

/-- A list of numbers for the wire. -/
private def aux_nats (a : Array Nat) : Json :=
  Json.arr (a.map fun (n : Nat) => Json.num (n : Lean.JsonNumber))

/-- A matrix in compressed rows for the wire. -/
private def aux_show (dops : DtypeOps 𝕋) (A : SparseMatrixData 𝕋) : Json :=
  Json.mkObj [("rowStart", aux_nats A.rowStart), ("columns", aux_nats A.columns),
    ("values", showFloatScalars dops A.values)]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `sparseMatrix.ops`. -/
def handleSparseMatrix (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  checkFields "ops" req ["rows", "cols", "i", "j", "v", "x", "u"]
  if dops.guaranteed then
    throw s!"ops: not served at the guaranteed dtype `{dops.label}`: the sums are rounded to \
      nearest; use dtype `nearest`"
  -- the matrix from its coordinates
  let rows ← natField req "rows"
  let cols ← natField req "cols"
  let i ← natArrField req "i"
  let j ← natArrField req "j"
  let v ← readFloatScalars dops req "v"
  if i.size ≠ j.size || i.size ≠ v.size || i.any (· ≥ rows) || j.any (· ≥ cols) then
    throw "ops: `i`, `j`, `v` need one length and coordinates inside the size"
  let A := sparseMatrixFloat rows cols i j v
  -- the vectors of the products, and the column to append
  let x ← readFloatScalars dops req "x"
  let u ← readFloatScalars dops req "u"
  let square := rows == cols
  pure ([("matrix", aux_show dops A), ("dense", showFloatScalars dops A.denseFloat),
    ("transpose", aux_show dops A.transposeFloat)] ++
    (if x.size == cols then [("matvec", showFloatScalars dops (A.matvecFloat x)),
      ("matvecDown", showFloatScalars dops (A.matvecDownFloat x))] else []) ++
    (if square && u.size == rows then [("augmented", aux_show dops (A.augmentColumnFloat u))]
      else []) ++
    (if square then [("quadBoundUp", showFloatScalar dops A.quadBoundUpFloat)] else []))

/-- The ops of this file, without the `sparseMatrix.` prefix. -/
def sparseMatrixOpNames : List String := ["ops"]

/-- `op` of `sparseMatrix.`, run; `none` for a name this file does not serve. -/
def handleSparseMatrixOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "ops" => some (handleSparseMatrix dops req)
  | _ => none

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
