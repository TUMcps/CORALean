module

public import CORALean.ContSet.Interval.Float.Operations.RandCornerFloat
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# An extreme point of an interval matrix is a corner of it

At `ℝ` every entry of `Interval.randCornerFloat` is one of its two bounds, so the corner lies in
the interval.

## Inputs
* `n` – dimension
* `lo` – lower bound
* `hi` – upper bound
* `x` – point that selects the halves

## Hypotheses
* `lo_le_hi` – the interval is not empty

## Conclusion
* every entry is a bound and lies between the bounds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.randCornerFloat_mem {n : ℕ} (lo hi x : Vec ℝ n)
    (lo_le_hi : ∀ i, lo i ≤ hi i) : -- --- CONCL ---
    ∀ i, (Interval.randCornerFloat lo hi x i = lo i ∨ Interval.randCornerFloat lo hi x i = hi i) ∧
      Interval.randCornerFloat lo hi x i ∈ Set.Icc (lo i) (hi i) := by -- --- PROOF ---
  intro i
  unfold Interval.randCornerFloat
  split_ifs
  · exact ⟨Or.inl rfl, Set.left_mem_Icc.2 (lo_le_hi i)⟩
  · exact ⟨Or.inr rfl, Set.right_mem_Icc.2 (lo_le_hi i)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
