module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# The matrices at one substep of a step

What `LinearSys.substepNodesFloat` keeps of the time `t = θ Δt` of a step: `e^{At}` and
`∫₀ᵗ e^{As} ds` as float matrices with a radius in the balanced norm each, and `θ` between floats.

## Inputs
* `𝕋` – scalar type
* `n` – number of states

## Output
* the matrices, their radii and the fraction of the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The matrices at the time `θ Δt` of a step. -/
structure LinearSys.SubstepNode (𝕋 : Type) (n : ℕ) where
  /-- `e^{At}` and its radius. -/
  E : Mat 𝕋 n n × 𝕋
  /-- `∫₀ᵗ e^{As} ds` and its radius. -/
  Γ : Mat 𝕋 n n × 𝕋
  /-- The fraction `θ`, from below and from above. -/
  θ : 𝕋 × 𝕋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
