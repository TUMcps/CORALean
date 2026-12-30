module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Checking a certificate that a halfspace system has no point

Rows `aᵀx ≤ b` with float coefficients have no solution if a nonnegative combination `y` of them
has a zero left side and a negative right side (Farkas). The check is exact, in ℚ.

## Inputs
* `rows` – the rows `(a, b)`
* `y` – one weight per row

## Output
* whether `y` certifies that no point satisfies every row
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

/-- Whether `y ≥ 0` combines the rows into `0 ≤ negative`, in exact arithmetic. -/
def farkasEmpty (rows : List ((Fin n → 𝕋) × 𝕋)) (y : List ℚ) : Bool :=
  (y.length == rows.length) && y.all (fun v => (0 ≤ v : Bool)) &&
    ((List.finRange n).all fun i =>
      ((y.zip rows).map fun p => p.1 * ToRat.toRat (p.2.1 i)).sum == 0) &&
    (((y.zip rows).map fun p => p.1 * ToRat.toRat p.2.2).sum < 0 : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
