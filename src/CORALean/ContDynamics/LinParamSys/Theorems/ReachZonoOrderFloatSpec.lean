module

public import CORALean.ContDynamics.LinParamSys.Definitions.IsOrderAdmissibleFloat
public import CORALean.ContDynamics.LinParamSys.Operations.Canonical
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoOrderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AdmissibleOrderFloat

@[expose] public section

/-!
# `LinParamSys.reachZonoOrderFloat` returns an order both remainders admit

## Inputs
* `sys` – system
* `Δt` – step size
* `η₀` – requested Taylor order
* `fuel` – number of orders tried

## Hypotheses
* none

## Conclusion
* the returned order is at least two and admissible for the exponential and for the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

omit [ToRat 𝕋] in
theorem LinParamSys.reachZonoOrderFloat_spec (sys : LinParamSys 𝕄𝒵[𝕋] n) {Δt : 𝕋}
    {η₀ fuel : ℕ} : -- --- CONCL ---
    ∀ η ∈ sys.reachZonoOrderFloat Δt η₀ fuel,
      toReal (MatExp.normUpperBound (Zonotope.matSmul Δt Δt sys.A).matInterval)
          / ((η : ℝ) + 2) ≤ 1 / 2 ∧
        (LinParamSys.canonical (𝕄 := ℐ[𝕋])
          sys.A.matInterval).IsOrderAdmissibleFloat Δt Δt η := by -- --- PROOF ---
  intro η hη
  obtain ⟨hnorm, hle⟩ := MatExp.admissibleOrder_spec _ hη
  have hden : (0:ℝ) < (η : ℝ) + 2 := by positivity
  rw [toReal_maximum] at hnorm
  exact ⟨le_trans (div_le_div_of_nonneg_right (le_max_left _ _) hden.le) hnorm,
    le_trans (le_max_right _ _) hle,
    le_trans (div_le_div_of_nonneg_right (le_max_right _ _) hden.le) hnorm⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
