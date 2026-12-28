module

public import CORALean.DiscrDynamics.GridPartition.Definitions.GridPartitionFloat
public import CORALean.DiscrDynamics.GridPartition.Operations.NrOfCellsFloat
public import CORALean.DiscrDynamics.GridPartition.Operations.Basic

@[expose] public section

/-!
# `GridPartition.intersectingCells`, generic in the scalar

`Partition::intersecting_cells` of CORA.cpp (CORA's `@partition/intersectingCells`) for the box
`[lo, hi]`, in CORA.cpp's order: per dimension the segments that meet the box within `tol`, their
combinations in cell order, and `0` (the outside) where the box leaves the grid. At `ℝ` with CORA's
tolerance it is `GridPartition.intersectingCells` (`GridPartition.intersectingCells_real`).

## Inputs
* `P` – grid partition
* `tol` – how close a box is to a segment that it meets
* `lo` – lower bounds of the box
* `hi` – upper bounds of the box

## Output
* the cell numbers, `0` for the outside
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def GridPartition.intersectingCells (P : GridPartition 𝕋 n) (tol : 𝕋) (lo hi : Fin n → 𝕋) :
    List ℕ :=
  -- the segments of every dimension with upper >= lo - tol and lower <= hi + tol
  let meet : Fin n → List ℕ := fun j => (List.range' 1 (P.nrOfSegments j)).filter fun k =>
    le (addDown (lo j) (neg tol)) (P.dividers j k) &&
      le (P.dividers j (k - 1)) (addUp (hi j) tol)
  if n = 0 ∨ ∃ j, meet j = [] then [0]
  else
    -- the combinations in cell order, and the outside where the box leaves the grid
    let MX := (List.range' 1 (GridPartition.nrOfCells P)).filter fun c =>
      ∀ j, CORALean.GridPartition.i2s P.nrOfSegments c j ∈ meet j
    if ∃ j, (!le (P.dividers j 0) (lo j)) ∨ (!le (hi j) (P.dividers j (P.nrOfSegments j)))
    then MX ++ [0] else MX

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
