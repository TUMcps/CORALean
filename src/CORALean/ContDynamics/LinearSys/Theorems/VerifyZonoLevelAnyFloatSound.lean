module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelAnyFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoLevelFloat
public import CORALean.ContDynamics.LinearSys.Theorems.VerifyZonoLevelSubstepsFloatSound

@[expose] public section

/-!
# The enclosures of a step size of any norm hold what a step needs

`LinearSys.verifyZonoLevelAnyFloat` returns the enclosures of `LinearSys.verifyZonoLevelFloat` or
those from substeps; both have `LinearSys.IsVerifyZonoLevel`.

## Inputs
* `sys` – linear system
* `s` – float scales
* `u₀` – float box of the constant input
* `MU` – float box of the generators of the input
* `u0r` – constant input
* `Mr` – generators of the input
* `Δt` – float step size
* `full` – whether the correction matrix of the state is computed
* `speed` – whether the curvature is bounded from the speed

## Hypotheses
* `hs` – the scales are positive
* `hu` – the constant input lies in its box
* `hM` – the input's generators lie in their box

## Conclusion
* returned enclosures are those of `Δt` and hold what the step needs
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.verifyZonoLevelAnyFloat_sound (sys : LinearSys 𝕋 n) {s : Vec 𝕋 n}
    (hs : ∀ i, 0 < toReal (s i)) {u₀ : Interval (Mat 𝕋 n 1)} {MU : Interval (Mat 𝕋 n p)}
    {u0r : Mat ℝ n 1} (hu : u0r ∈ u₀.toSet) {Mr : Mat ℝ n p} (hM : Mr ∈ MU.toSet) (Δt : 𝕋)
    (full speed : Bool) : -- --- CONCL ---
    ∀ L ∈ LinearSys.verifyZonoLevelAnyFloat sys.A s u₀ MU Δt full speed,
      L.Δt = Δt ∧ sys.IsVerifyZonoLevel (toRealVec s) u0r Mr full L := by -- --- PROOF ---
  intro L hL
  rw [Option.mem_def, LinearSys.verifyZonoLevelAnyFloat] at hL
  split at hL
  · rename_i L' h
    obtain rfl := Option.some.inj hL
    exact LinearSys.verifyZonoLevelFloat_sound sys hs hu hM Δt full speed L' h
  · exact LinearSys.verifyZonoLevelSubstepsFloat_sound sys hs hu hM Δt full speed L hL

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
