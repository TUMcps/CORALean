module

@[expose] public section

/-!
# A sparse matrix by compressed rows

CORA.cpp's `SparseMatrix` as data (`SparseMatrixData`): the entries of row `r` are `rowStart[r]`
to `rowStart[r + 1]` of `columns` and `values`, by increasing column.
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- ========================================  MAIN TYPE  ========================================= --

/-- A sparse matrix by compressed rows: the entries of row `r` are `rowStart[r]` to
`rowStart[r + 1]` of `columns` and `values`, by increasing column. -/
structure SparseMatrixData (𝕋 : Type) where
  /-- The number of rows. -/
  rows : Nat
  /-- The number of columns. -/
  cols : Nat
  /-- Where each row starts, and the number of entries at the end. -/
  rowStart : Array Nat
  /-- The column of each entry. -/
  columns : Array Nat
  /-- The value of each entry. -/
  values : Array 𝕋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
