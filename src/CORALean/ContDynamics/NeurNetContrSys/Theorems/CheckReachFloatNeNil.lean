module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.CheckReachFloat

@[expose] public section

/-!
# A passed check of a closed loop saw a step

`checkReachFloat` accepts no run without a period.

## Inputs
* `specs` – the specifications
* `δs` – durations of the steps, a list per period
* `X₀` – the set at time `0`
* `Ws` – the sets of every step

## Hypotheses
* `h` – the check passed

## Conclusion
* the run has a period
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeurNetContrSys.checkReachFloat_ne_nil (specs : List (NeurNetContrSys.VerifySpec 𝕋 n))
    (δs : List (List ℚ)) (X₀ : Zonotope (Vec 𝕋 n))
    (Ws : List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))))
    (h : NeurNetContrSys.checkReachFloat specs δs X₀ Ws = true) : -- --- CONCL ---
    Ws ≠ [] := by -- --- PROOF ---
  rintro rfl
  simp [NeurNetContrSys.checkReachFloat, NeurNetContrSys.step_timed] at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
