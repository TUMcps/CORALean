module

public import CORALean.ContSet.Interval.Real.Theorems.MemMat
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# An interval matrix is compact

Entry by entry a closed interval, so a product of compact sets.

## Inputs
* `I` – interval matrix

## Hypotheses
* none

## Conclusion
* the interval matrix is compact
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.isCompact_toSet_mat (I : Interval (Mat ℝ m n)) : -- --- CONCL ---
    IsCompact I.toSet := by -- --- PROOF ---
  have h : I.toSet = Set.univ.pi fun i => Set.univ.pi fun j => Set.Icc (I.inf i j) (I.sup i j) := by
    ext M
    rw [Interval.mem_mat_iff]
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [h]
  exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
