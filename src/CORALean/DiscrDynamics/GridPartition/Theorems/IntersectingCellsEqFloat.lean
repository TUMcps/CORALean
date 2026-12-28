module

public import CORALean.DiscrDynamics.GridPartition.Operations.IntersectingCellsFloat
public import CORALean.DiscrDynamics.GridPartition.Operations.IntersectingCells
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# The generic `intersectingCells` at the reals is the exact one

With CORA's tolerance, `Float.GridPartition.intersectingCells` at `ℝ` returns exactly the cells of
`GridPartition.intersectingCells`.

## Inputs
* `P` – partition with real dividers
* `lo` – lower bounds of the box
* `hi` – upper bounds of the box

## Hypotheses
* none

## Conclusion
* the two lists of cells are equal
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem GridPartition.intersectingCells_real (P : Float.GridPartition ℝ n)
    (lo hi : Vec ℝ n) : -- --- CONCL ---
    Float.GridPartition.intersectingCells P GridPartition.tol lo hi
      = P.nominal.intersectingCells ⟨lo, hi⟩ := by -- --- PROOF ---
  -- the segments that meet the box are the same, and so is the test whether it leaves the grid
  have meet : ∀ j, ((List.range' 1 (P.nrOfSegments j)).filter fun k =>
        FloatOps.le (FloatOps.addDown (lo j) (FloatOps.neg GridPartition.tol)) (P.dividers j k) &&
          FloatOps.le (P.dividers j (k - 1)) (FloatOps.addUp (hi j) GridPartition.tol))
      = P.nominal.step_meetingSubscripts ⟨lo, hi⟩ j := by
    intro j
    refine List.filter_congr fun k _ => ?_
    -- at the reals the two comparisons are the exact ones
    rw [Bool.decide_and, sub_eq_add_neg]
    rfl
  have leaves : (∃ j, (!FloatOps.le (P.dividers j 0) (lo j)) = true ∨
        (!FloatOps.le (hi j) (P.dividers j (P.nrOfSegments j))) = true) ↔
      ∃ j, lo j < P.dividers j 0 ∨ P.dividers j (P.nrOfSegments j) < hi j := by
    refine exists_congr fun j => ?_
    change (!@Decidable.decide (P.dividers j 0 ≤ lo j) _) = true ∨
      (!@Decidable.decide (hi j ≤ P.dividers j (P.nrOfSegments j)) _) = true ↔ _
    simp
  -- so the two lists agree branch by branch
  unfold Float.GridPartition.intersectingCells GridPartition.intersectingCells
  simp only [meet, leaves]
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
