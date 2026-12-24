module

public import CORALean.ContDynamics.Reach.Operations.HorizonStep
public import CORALean.Global.Float.NearestAtIsNearest

@[expose] public section

/-!
# The steps of `horizonStep` reach the horizon

Where `horizonStep` counts `n > 0` steps, `n` steps of its step size end at or after the horizon,
in exact arithmetic, and the step size is not smaller than the given one.

## Inputs
* `h` – the step size
* `tStart` – start time
* `tFinal` – time horizon

## Hypotheses
* `hn` – the count of steps is positive

## Conclusion
* the step size is at least `h`, and its steps reach the horizon
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

namespace Reach


-- =======================================  MAIN THEOREM  ======================================= --

theorem horizonStep_covers (h tStart tFinal : ℚ)
    (hn : 0 < (horizonStep h tStart tFinal).2) : -- --- CONCL ---
    h ≤ (horizonStep h tStart tFinal).1 ∧
      tFinal - tStart ≤
        (horizonStep h tStart tFinal).1 * (horizonStep h tStart tFinal).2 := by -- --- PROOF ---
  unfold horizonStep at hn ⊢
  dsimp only at hn ⊢
  -- without a count there are no steps
  split_ifs at hn ⊢ with hg hlt
  · -- the steps of `h` end before the horizon: the rounded-up quotient takes its place
    have hpos : (0 : ℚ) < ((step_stepCount h tStart tFinal).toNat : ℚ) := by exact_mod_cast hn
    have hq := (ceilAt_isLeastAbove (p := 53) (emin := -1074) (by norm_num)
      ((tFinal - tStart) / ((step_stepCount h tStart tFinal).toNat : ℚ))).2.1
    rw [div_le_iff₀ hpos] at hq
    refine ⟨?_, hq⟩
    exact le_of_lt (lt_of_mul_lt_mul_right (hlt.trans_le hq) hpos.le)
  · -- they reach it already
    exact ⟨le_rfl, not_lt.mp hlt⟩
  · exact absurd hn (lt_irrefl 0)

end Reach

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
