module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import CORALean.Global.SparseMatrixData

@[expose] public section

/-!
# CORA.cpp's sparse matrix, in its order

CORA.cpp's `SparseMatrix` (`global/sparse_matrix/`): compressed rows built from coordinates sorted
by row, then column, equal coordinates summed in the order given (a sum of zero stays stored); the
product with a vector summed from the first entry (`matvecFloat`) or from the last
(`matvecDownFloat`); the transpose and the matrix with a column appended; the quadratic-form bound
`max_i (M_ii + ½ Σ_{j≠i} (|M_ij| + |M_ji|))` merged over the stored entries of `M` and `Mᵀ` from the
last column down, the maximum seeded at the last row.

## Inputs
* `A` – the sparse matrix
* `x` – a vector, `u` – the column appended

## Output
* the matrix, the product or the bound, in the scalar's rounding
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


namespace SparseMatrixFloat


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The entries by row, then column; equal coordinates keep their order. -/
@[step_of sparseMatrixFloat]
def step_sortedFloat (i j : Array Nat) (v : Array 𝕋) : List (Nat × Nat × 𝕋) :=
  (List.range i.size).map (fun k => (i.getD k 0, j.getD k 0, v.getD k zero)) |>.mergeSort
    fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1))

/-- The compressed rows of the sorted entries; equal coordinates are summed in order. -/
@[step_of sparseMatrixFloat]
def step_compressFloat (rows cols : Nat) (entries : List (Nat × Nat × 𝕋)) : SparseMatrixData 𝕋 :=
  let init : Array Nat × Array Nat × Array 𝕋 × Option (Nat × Nat) :=
    (Array.replicate (rows + 1) 0, #[], #[], none)
  let (counts, columns, values, _) := entries.foldl
    (fun (counts, columns, values, prev) (r, c, x) =>
      if prev == some (r, c) then
        (counts, columns, values.modify (values.size - 1) (addUp · x), prev)
      else (counts.modify (r + 1) (· + 1), columns.push c, values.push x, some (r, c))) init
  -- the running sum of the counts
  let rowStart := (List.range rows).foldl (fun (s : Array Nat) r =>
    s.set! (r + 1) (s.getD r 0 + s.getD (r + 1) 0)) counts
  { rows, cols, rowStart, columns, values }

/-- The entries of row `r` as the range of their positions. -/
@[step_of sparseMatrixFloat]
def step_rangeFloat (A : SparseMatrixData 𝕋) (r : Nat) : List Nat :=
  List.range (A.rowStart.getD (r + 1) 0 - A.rowStart.getD r 0) |>.map (· + A.rowStart.getD r 0)

/-- The absolute value as CORA.cpp takes it: `-a` where `a ≤ -a`, else `a` (so `|0|` is `-0`). -/
@[step_of SparseMatrixData.quadBoundUpFloat]
def step_absoluteFloat (a : 𝕋) : 𝕋 := if le a (neg a) then neg a else a

/-- The bound of row `i`: the diagonal and half the sum over the other columns, merging the entries
of row `i` of `M` and of `Mᵀ` by column from the largest. -/
@[step_of SparseMatrixData.quadBoundUpFloat]
def step_rowBoundFloat (M T : SparseMatrixData 𝕋) (i : Nat) : 𝕋 :=
  let a0 := M.rowStart.getD i 0
  let b0 := T.rowStart.getD i 0
  let steps := (M.rowStart.getD (i + 1) 0 - a0) + (T.rowStart.getD (i + 1) 0 - b0)
  let (diagonal, sum, _, _) := (List.range steps).foldl (fun (diagonal, sum, a, b) _ =>
    if a ≤ a0 ∧ b ≤ b0 then (diagonal, sum, a, b) else
    -- the largest column left in either row
    let ja : Option Nat := if a > a0 then some (M.columns.getD (a - 1) 0) else none
    let jb : Option Nat := if b > b0 then some (T.columns.getD (b - 1) 0) else none
    let j := max (ja.getD 0) (jb.getD 0)
    let useA := ja == some j
    let useB := jb == some j
    let mij := if useA then M.values.getD (a - 1) zero else zero
    let mji := if useB then T.values.getD (b - 1) zero else zero
    let a' := if useA then a - 1 else a
    let b' := if useB then b - 1 else b
    if j == i then (mij, sum, a', b')
    else (diagonal, addUp (addUp (step_absoluteFloat mij) (step_absoluteFloat mji)) sum, a', b'))
    (zero, zero, M.rowStart.getD (i + 1) 0, T.rowStart.getD (i + 1) 0)
  addUp diagonal (half sum)


-- =====================================  MAIN DEFINITION  ====================================== --

end SparseMatrixFloat

open SparseMatrixFloat

/-- `SparseMatrix(rows, cols, i, j, v)`: the compressed rows of the coordinates. -/
def sparseMatrixFloat (rows cols : Nat) (i j : Array Nat) (v : Array 𝕋) : SparseMatrixData 𝕋 :=
  -- 1. the entries by row, then column; equal coordinates keep their order
  let sorted := step_sortedFloat i j v
  -- 2. equal coordinates are summed
  step_compressFloat rows cols sorted

/-- `SparseMatrix::matvec`: row by row the sum of its entries times `x`, from the first. -/
def SparseMatrixData.matvecFloat (A : SparseMatrixData 𝕋) (x : Array 𝕋) : Array 𝕋 :=
  (List.range A.rows).toArray.map fun r =>
    (step_rangeFloat A r).foldl (fun s k =>
      addUp s (mulUp (A.values.getD k zero) (x.getD (A.columns.getD k 0) zero))) zero

/-- `SparseMatrix::matvec_down`: the same summed from the last entry. -/
def SparseMatrixData.matvecDownFloat (A : SparseMatrixData 𝕋) (x : Array 𝕋) : Array 𝕋 :=
  (List.range A.rows).toArray.map fun r =>
    (step_rangeFloat A r).reverse.foldl (fun s k =>
      addUp (mulUp (A.values.getD k zero) (x.getD (A.columns.getD k 0) zero)) s) zero

/-- `SparseMatrix::host_dense`: the dense matrix row by row, zero where nothing is stored. -/
def SparseMatrixData.denseFloat (A : SparseMatrixData 𝕋) : Array 𝕋 :=
  (List.range (A.rows * A.cols)).toArray.map fun p =>
    ((step_rangeFloat A (p / A.cols)).find? fun k => A.columns.getD k 0 == p % A.cols).elim zero
      fun k => A.values.getD k zero

/-- `SparseMatrix::transpose`: each entry `(r, c)` becomes `(c, r)`. -/
def SparseMatrixData.transposeFloat (A : SparseMatrixData 𝕋) : SparseMatrixData 𝕋 :=
  let entries := (List.range A.rows).flatMap fun r =>
    (step_rangeFloat A r).map fun k => (A.columns.getD k 0, r)
  sparseMatrixFloat A.cols A.rows (entries.map (·.1)).toArray (entries.map (·.2)).toArray A.values

/-- `SparseMatrix::augment_column`: each row keeps its entries and gets the entry of `u` after them
(a zero is not stored). -/
def SparseMatrixData.augmentColumnFloat (A : SparseMatrixData 𝕋) (u : Array 𝕋) :
    SparseMatrixData 𝕋 :=
  let (rowStart, columns, values) := (List.range A.rows).foldl
    (fun (rowStart, columns, values) r =>
      let (columns, values) := (step_rangeFloat A r).foldl
        (fun (cs, vs) k => (cs.push (A.columns.getD k 0), vs.push (A.values.getD k zero)))
        (columns, values)
      let x := u.getD r zero
      let (columns, values) :=
        if le x zero && le zero x then (columns, values) else (columns.push A.rows, values.push x)
      (rowStart.push values.size, columns, values)) (#[0], #[], #[])
  { rows := A.rows + 1, cols := A.rows + 1, rowStart := rowStart.push values.size, columns, values }

/-- `SparseMatrix::quad_bound_up`: the bound of the quadratic form, the maximum over the rows from
the last, seeded at the last row. -/
def SparseMatrixData.quadBoundUpFloat (A : SparseMatrixData 𝕋) : 𝕋 :=
  -- 1. the transpose, to merge the rows of M and of M'
  let T := A.transposeFloat
  -- 2. row by row, from the last
  let bound := (List.range A.rows).foldl (fun (bound : 𝕋) k =>
    let row := step_rowBoundFloat A T (A.rows - 1 - k)
    if k == 0 then row
    else if le row bound then bound else if ltStrict bound row then row else addUp row bound) zero
  -- 3. the empty matrix has bound 0
  if A.rows == 0 then zero else bound

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
