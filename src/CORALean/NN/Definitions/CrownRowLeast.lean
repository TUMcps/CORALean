module

public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# What a row of the backward pass says at a point

The least value of a `CrownRow` at `x`: `μ · x + c - s - g · |x|`, the row within its gap `g`, the
constant and what the rounding was charged.

## Inputs
* `ρ` – the row
* `x` – the point

## Output
* the least value
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `μ · x + c - s - g · |x|`. -/
noncomputable def CrownRow.least (ρ : CrownRow 𝕋 n) (x : Vec ℝ n) : ℝ :=
  ∑ j, toReal (ρ.row j) * x j + toReal ρ.const - toReal ρ.slack - ∑ j, toReal (ρ.gap j) * |x j|

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
