module

public import CORALean.ContSet.Taylm.Float.Definitions.Basic
public import CORALean.ContSet.Taylm.Float.Operations.Basic

@[expose] public section

/-!
# `Taylm.HasPiece`

What a branch and bound keeps: one of its boxes holds the point, and the bounds on that box hold the
value there.

## Inputs
* `l` – the boxes with their bounds
* `t` – the point
* `y` – the value there

## Output
* whether one of the boxes and its bounds hold them
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- A piece of `l`, a box with bounds, holds the point `t` and the value `y`. -/
def Taylm.HasPiece (l : List ((Fin n → Interval 𝕋) × Interval 𝕋)) (t : Vec ℝ n) (y : ℝ) : Prop :=
  ∃ p ∈ l, Taylm.IsInBox p.1 t ∧ Taylm.IsInRange p.2 y

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
