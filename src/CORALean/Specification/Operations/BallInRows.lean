module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Checking the distance from a point to the boundary of a halfspace system

The radius `r` is small enough if the ball of radius `r` around `x` satisfies every row
`aᵀy ≤ b`, the radius `R` large enough if some row is reached within it. Both are decided in ℚ by
squares, without a square root.

## Inputs
* `rows` – the rows `(a, b)`
* `x` – the point
* `r` – the lower radius
* `R` – the upper radius

## Output
* whether `r` is within and `R` beyond the distance to the boundary
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every row keeps the ball of radius `r`, and some row is reached within the radius `R`. -/
def ballInRows (rows : List ((Fin n → 𝕋) × 𝕋)) (x : Fin n → 𝕋) (r R : ℚ) : Bool :=
  let slack := fun (p : (Fin n → 𝕋) × 𝕋) =>
    ToRat.toRat p.2 - ((List.finRange n).map fun i => ToRat.toRat (p.1 i) * ToRat.toRat (x i)).sum
  let norm := fun (p : (Fin n → 𝕋) × 𝕋) =>
    ((List.finRange n).map fun i => ToRat.toRat (p.1 i) ^ 2).sum
  (0 ≤ r : Bool) && (0 ≤ R : Bool) &&
    rows.all (fun p => (0 ≤ slack p : Bool) && (r ^ 2 * norm p ≤ slack p ^ 2 : Bool)) &&
    rows.any (fun p => (0 < norm p : Bool) && (slack p ^ 2 ≤ R ^ 2 * norm p : Bool))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
