module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoStateFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ScaleConjMatZonoFloat
public import CORALean.ContSet.Zonotope.Float.Operations.DivRows
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# Reachability with one uncertain parameter in balanced states, in floats

For systems whose entries differ by orders of magnitude the norm of `A Δt` is large in the given
states and small in others: `y = S⁻¹ x` with `S = diag s` follows `y' = (S⁻¹ A S) y + S⁻¹ v`. The
sets of `y` are multiplied by `S`. The caller gives the scales, powers of two
(`MatExp.balanceScalesFloat`), so the change of the states rounds nothing; scales that are not
positive are refused.

## Inputs
* `s` – scales of the states
* `A` – matrix zonotope of the system, one generator
* `X₀` – initial set
* `V` – input set in the state space
* `Δt` – step size
* `η₀` – Taylor order, raised until it admits the step
* `ρ` – zonotope order
* `N` – number of steps

## Output
* per step the set at its end and the set over it, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `S` times the sets of `y = S⁻¹ x`, `S = diag s`. -/
def LinParamSys.reachZonoBalancedFloat (s : Vec 𝕋 n) (A : Zonotope (Mat 𝕋 n n))
    (X₀ V : Zonotope (Vec 𝕋 n)) (Δt : 𝕋) (η₀ ρ N : ℕ) :
    Option (List (LinearSys.StepSets (Zonotope (Vec 𝕋 n)))) := do
  guard ((List.finRange n).all fun i => ltStrict zero (s i))
  let Rs ← LinParamSys.reachZonoStateFloat (MatExp.scaleConjMatZono s A)
    (Zonotope.divRows s X₀) (Zonotope.divRows s V) Δt η₀ ρ N
  let S : Mat 𝕋 n n := diagonalBlock s
  pure (Rs.map fun R => ⟨Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) S R.Rtp,
    Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) S R.Rti⟩)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
