module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.EnergyGrowthFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.EnergyGrowthOfWeightFloat

@[expose] public section

/-!
# `MatExp.energyGrowthFloat` bounds the balanced growth of `e^{tA}` by `c e^{rt}`

The proposed weight is checked by `MatExp.energyGrowthOfWeightFloat`, whose bound holds for every
weight and rate.

## Inputs
* `A` – float system matrix
* `s` – float scales
* `r` – float rate

## Hypotheses
* `hs` – the scales are positive

## Conclusion
* an accepted factor `c` bounds the balanced norm of `e^{tA}` by `c e^{rt}` at every `t ≥ 0`
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix NormedSpace FloatOps SoundFloatArithmetic

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.norm_scaleConj_exp_le_energyGrowthFloat (A : Mat 𝕋 n n) {s : Vec 𝕋 n} (r : 𝕋)
    (hs : ∀ i, 0 < toReal (s i)) : -- --- CONCL ---
    ∀ c ∈ MatExp.energyGrowthFloat A s r, ∀ t : ℝ, 0 ≤ t →
      ‖Real.MatExp.scaleConj (toRealVec s) (exp (t • toRealMat A))‖ ≤
        toReal c * Real.exp (t * toReal r) := by -- --- PROOF ---
  intro c hc
  obtain ⟨⟨h, P⟩, _, hc⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp hc)
  exact MatExp.norm_scaleConj_exp_le_energyGrowthOfWeightFloat A r h P hs c (Option.mem_def.mpr hc)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
