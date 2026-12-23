module

public import CORALean.ContDynamics.Reach.Operations.Horizon
public import CORALean.ContDynamics.Reach.Operations.Steps

@[expose] public section

/-!
# The whole steps up to `Reach.horizon` cover the final time

`Reach.steps` accepts the horizon, which is `tFinal` or less than one step after it. So what a reach
algorithm guarantees up to `Reach.horizon` holds on all of `[tStart, tFinal]`.

## Inputs
* `tStart` – start time
* `tFinal` – final time
* `timeStep` – step size

## Hypotheses
* `hΔ` – the step is positive
* `hT` – the final time is not before the start

## Conclusion
* the horizon is a whole number of steps, and `tFinal` at most one step before it
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem Reach.horizon_spec {tStart tFinal timeStep : ℚ} (hΔ : 0 < timeStep)
    (hT : tStart ≤ tFinal) : -- --- CONCL ---
    (Reach.steps tStart (Reach.horizon tStart tFinal timeStep) timeStep
        = some ⌈(tFinal - tStart) / timeStep⌉₊) ∧
      tFinal ≤ Reach.horizon tStart tFinal timeStep ∧
      Reach.horizon tStart tFinal timeStep < tFinal + timeStep := by -- --- PROOF ---
  have hq : 0 ≤ (tFinal - tStart) / timeStep := div_nonneg (by linarith) hΔ.le
  have h1 := Nat.le_ceil ((tFinal - tStart) / timeStep)
  have h2 := Nat.ceil_lt_add_one hq
  rw [div_le_iff₀ hΔ] at h1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hΔ] at h2
  rw [Reach.horizon, if_neg (not_lt.2 hT)]
  refine ⟨?_, by linarith, by linarith⟩
  -- the quotient is the number of steps itself
  have h : (tStart + (⌈(tFinal - tStart) / timeStep⌉₊ : ℚ) * timeStep - tStart) / timeStep
      = (⌈(tFinal - tStart) / timeStep⌉₊ : ℚ) := by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hΔ.ne']
  simp only [Reach.steps, h]
  simp [hΔ]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
