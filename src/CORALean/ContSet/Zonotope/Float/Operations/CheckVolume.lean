module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Whether a number is the volume of a zonotope, up to a tolerance

The volume is `2ⁿ` times the sum of `|det|` over every selection of `n` generators, exact over ℚ.

## Inputs
* `h` – number of generators
* `tol` – relative tolerance
* `G` – the generators
* `v` – the claimed volume

## Output
* whether `v` is near the volume
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The exact volume. -/
@[step_of Zonotope.checkVolume]
def Zonotope.step_volume {h : ℕ} (G : Fin h → Fin n → ℚ) : ℚ :=
  2 ^ n * ∑ S : Finset (Fin h), if hS : S.card = n then
    |(Matrix.of fun i k => G (S.orderEmbOfFin hS k) i : Matrix (Fin n) (Fin n) ℚ).det|
  else 0


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.checkVolume {h : ℕ} (tol : ℚ) (G : Fin h → Fin n → ℚ) (v : ℚ) : Bool :=
  (|v - Zonotope.step_volume G| ≤ tol * (Zonotope.step_volume G + 1) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
