module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachAdaptiveInit

@[expose] public section

/-!
# `ContDynamics/NonlinearSys/Theorems`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ========================  `NonlinearSys.linReachAdaptiveInit_exact`  ========================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The first state of `reach_adaptive` starts at `tStart` from `R0`, its sets both `R0`. -/
theorem NonlinearSys.linReachAdaptiveInit_exact (o : NonlinearSys.LinReachAdaptiveOptions 𝕋)
    (R0 : Zonotope (Vec 𝕋 n)) : let s := NonlinearSys.linReachAdaptiveInit o R0
      s.R = R0 ∧ s.Rτ = R0 ∧ s.t = o.tStart := ⟨rfl, rfl, rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
