module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalInvNatFloat
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# Division by a count holds the quotient

For a box times the bracketed reciprocal, `M / i` of every `M` of the box lies in the result, if
the count rounded down is above zero.

## Inputs
* `i` – divisor
* `I` – interval matrix
* `M` – matrix

## Hypotheses
* `hi` – the count rounded down is positive
* `hM` – `M` lies in `I`

## Conclusion
* `M / i` lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.mem_invNatSmul (i : ℕ) (I : Interval (Mat 𝕋 n n)) {M : Mat ℝ n n}
    (hi : 0 < toReal (nsmulDown i (one : 𝕋))) (hM : M ∈ I.toSet) : -- --- CONCL ---
    (i : ℝ)⁻¹ • M ∈ (MatExp.invNatSmul i I).toSet := by -- --- PROOF ---
  have hlo : toReal (nsmulDown i (one : 𝕋)) ≤ i := by
    have h := nsmulDown_le i (one : 𝕋)
    rw [toReal_one] at h
    simpa using h
  have hhi : (i : ℝ) ≤ toReal (nsmulUp i (one : 𝕋)) := by
    have h := le_nsmulUp i (one : 𝕋)
    rw [toReal_one] at h
    simpa using h
  have hi' : (0 : ℝ) < i := lt_of_lt_of_le hi hlo
  -- the reciprocal between the two quotients
  refine Interval.smul_outer ?_ ?_ I hM
  · have h := divDown_le_div (one : 𝕋) (nsmulUp i one) (lt_of_lt_of_le hi' hhi)
    rw [toReal_one, one_div] at h
    exact h.trans (inv_anti₀ hi' hhi)
  · have h := div_le_divUp (one : 𝕋) (nsmulDown i one) hi
    rw [toReal_one, one_div] at h
    exact (inv_anti₀ hi hlo).trans h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
