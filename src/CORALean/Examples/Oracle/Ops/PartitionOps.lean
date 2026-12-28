import CORALean.DiscrDynamics.GridPartition.Operations.CellCenterFloat
import CORALean.DiscrDynamics.GridPartition.Operations.CellIndicesFloat
import CORALean.DiscrDynamics.GridPartition.Operations.CellIntervalsFloat
import CORALean.DiscrDynamics.GridPartition.Operations.CellPolytopesFloat
import CORALean.DiscrDynamics.GridPartition.Operations.CellSegmentsFloat
import CORALean.DiscrDynamics.GridPartition.Operations.CellZonotopesFloat
import CORALean.DiscrDynamics.GridPartition.Operations.IntersectingCellsFloat
import CORALean.DiscrDynamics.GridPartition.Operations.NrOfCellsFloat
import CORALean.Examples.Oracle.Ops.PartitionCodec
import CORALean.Examples.Oracle.Ops.SetCodec

/-!
# The partition ops: the cells of CORA's `partition`

A partition is `dividers`, one column per dimension, each of at least two increasing numbers. Cells
and segments count from 1, as in CORA. `cells` lists the cells asked for, all without it. A number
that is no cell is left out, except in `cellCenter`, which then gives no center, and in
`cellIndices`, which replies 0 for segments out of range.

## Inputs
* `dops` – dtype operations
* `op` – name of the operation after the dot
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

/-- The request's `cells`, all without it. -/
private def aux_cells {n : Nat} (P : Float.GridPartition 𝕋 n) (req : Json) :
    Except String (List Nat) :=
  match fieldOpt req "cells" with
  | none => pure (List.range' 1 P.nrOfCells)
  | some _ => do pure (← natArrField req "cells").toList

/-- A list of sets, printed one by one. -/
private def aux_sets {α : Type} (show_ : α → Json) (l : List α) : Json :=
  Json.arr (l.map show_).toArray


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `op` of `partition.`, run; `none` for a name this file does not serve. -/
@[noinline, nospecialize]
def handlePartitionOp (dops : DtypeOps 𝕋) (op : String) (req : Json) : Option Resp :=
  match op with
  | "nrOfCells" => some (do
    checkFields op req ["dividers"]
    let ⟨_, P⟩ ← parsePartition dops req
    pure [("value", Lean.toJson (Float.GridPartition.nrOfCells P))])
  -- a cell's segments and the cell of segments
  | "cellSegments" => some (do
    checkFields op req ["dividers", "cells"]
    let ⟨_, P⟩ ← parsePartition dops req
    let rows := Float.GridPartition.cellSegments P (← aux_cells P req)
    pure [("segments", aux_sets (fun s => Lean.toJson (Array.ofFn s)) rows)])
  | "cellIndices" => some (do
    checkFields op req ["dividers", "segments"]
    let ⟨n, P⟩ ← parsePartition dops req
    let rows ← (← arrField req "segments").toList.mapM fun j => do
      let a ← natArrField (Json.mkObj [("segments", j)]) "segments"
      if h : a.size = n then pure (fun i : Fin n => a[i])
      else throw s!"cellIndices: a row has {a.size} segments, expected {n}"
    pure [("cells", Lean.toJson (Float.GridPartition.cellIndices P rows))])
  -- the centers and the boxes of the cells
  | "cellCenter" => some (do
    checkFields op req ["dividers", "cells"]
    let ⟨_, P⟩ ← parsePartition dops req
    let boxes := Float.GridPartition.cellCenter P (← aux_cells P req)
    pure [("Is", aux_sets (printIntervalVec dops.showExact) boxes)])
  -- the constructed partition, its dividers, and the boxes of its cells
  | "build" => some (do
    checkFields op req ["dividers", "cells"]
    let ⟨_, P⟩ ← parsePartition dops req
    let boxes := Float.GridPartition.cellIntervals P (← aux_cells P req)
    let dividers := Array.ofFn fun j =>
      printVec dops.showExact fun k : Fin (P.nrOfSegments j + 1) => P.dividers j k
    pure [("dividers", Json.arr dividers),
      ("Is", aux_sets (printIntervalVec dops.showExact) boxes)])
  -- the cells that meet the box [lo, hi], `0` for the outside, and their segments
  | "intersectingCells" => some (do
    checkFields op req ["dividers", "I", "tol"]
    let ⟨n, P⟩ ← parsePartition dops req
    let I ← parseIntervalVecFixed dops.readExact n (← field req "I")
    let tol ← dops.readExact "tol" (← scalarField req "tol")
    let cells := Float.GridPartition.intersectingCells P tol I.inf I.sup
    pure [("cells", Lean.toJson cells.toArray),
      ("segments", aux_sets (fun s => Lean.toJson (Array.ofFn s))
        (Float.GridPartition.cellSegments P (cells.filter (· ≠ 0))))])
  | "cellIntervals" => some (do
    checkFields op req ["dividers", "cells"]
    let ⟨_, P⟩ ← parsePartition dops req
    let boxes := Float.GridPartition.cellIntervals P (← aux_cells P req)
    pure [("Is", aux_sets (printIntervalVec dops.showExact) boxes)])
  -- the same boxes as polytopes and as zonotopes
  | "cellPolytopes" => some (do
    checkFields op req ["dividers", "cells"]
    let ⟨_, P⟩ ← parsePartition dops req
    let sets := Float.GridPartition.cellPolytopes P (← aux_cells P req)
    pure [("Ps", aux_sets (printHPolytope dops.showExact) sets)])
  | "cellZonotopes" => some (do
    checkFields op req ["dividers", "cells"]
    let ⟨_, P⟩ ← parsePartition dops req
    let sets := Float.GridPartition.cellZonotopes P (← aux_cells P req)
    pure [("Zs", aux_sets (printZonotope dops.showExact) sets)])
  | _ => none

/-- Every op of this file, without the `partition.` prefix. -/
def partitionOpNames : List String :=
  [ "build", "cellCenter", "cellIndices", "cellIntervals", "cellPolytopes", "cellSegments",
    "cellZonotopes", "intersectingCells", "nrOfCells" ]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
