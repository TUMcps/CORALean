module

public import CORALean.ContSet.Interval.Float.Operations.RandPointFloat
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# A random point lies in its interval

At `ℝ` the point of `Interval.randPointFloat` at fractions in `[0, 1]` lies between the bounds.

## Inputs
* `n` – dimension
* `snap` – whether the fractions `0` and `1` take the bounds
* `lo` – lower bound
* `hi` – upper bound
* `u` – fractions

## Hypotheses
* `lo_le_hi` – the interval is not empty
* `u_nonneg` – no fraction is negative
* `u_le` – no fraction exceeds one

## Conclusion
* every entry of the point lies between its bounds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.randPointFloat_mem {n : ℕ} (snap : Bool) (lo hi u : Vec ℝ n)
    (lo_le_hi : ∀ i, lo i ≤ hi i) (u_nonneg : ∀ i, 0 ≤ u i)
    (u_le : ∀ i, u i ≤ 1) : -- --- CONCL ---
    ∀ i, Interval.randPointFloat snap lo hi u i ∈ Set.Icc (lo i) (hi i) := by -- --- PROOF ---
  intro i
  -- the two bounds, else a convex combination of them
  unfold Interval.randPointFloat
  split_ifs
  · exact Set.right_mem_Icc.2 (lo_le_hi i)
  · exact Set.left_mem_Icc.2 (lo_le_hi i)
  · change lo i + (hi i + -lo i) * u i ∈ _
    have w : 0 ≤ hi i + -lo i := by linarith [lo_le_hi i]
    have h0 := mul_nonneg w (u_nonneg i)
    have h1 := mul_le_mul_of_nonneg_left (u_le i) w
    exact ⟨by linarith, by linarith⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
