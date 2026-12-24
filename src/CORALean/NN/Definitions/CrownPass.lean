module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# A row on its way back, and what the layers after it give

The state of the reverse of CROWN's backward pass at some layer's outputs: the row there, and for a
value there what the layers after it give, per layer the gradient of its slopes, its input and the
loss of its offsets.

## Inputs
* `𝕋` – the scalars
* `n` – the number of outputs

## Output
* the type of the pairs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The row, and the entries of the layers after it for a value. -/
abbrev CrownPass (𝕋 : Type) (n : ℕ) := Vector 𝕋 n ×
    (Vector 𝕋 n → List (Array 𝕋 × Array 𝕋 × Array 𝕋))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
