module

public import CORALean.ContSet.ProbZonotope.Float.Operations.Basic
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a zonotope is the `m`-confidence zonotope of a probabilistic zonotope

Its center is that of the means, its first generators are those of the means, and the others
reproduce `m² Σ`.

## Inputs
* `tol` – tolerance, relative to the size of `m² Σ`
* `m` – the confidence bound
* `S` – the covariance
* `cm` – center of the means
* `Gm` – generators of the means
* `c` – claimed center
* `G` – claimed generators

## Output
* whether the claimed zonotope is that
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ProbZonotope.checkZonotope (tol m : ℚ) (S : Matrix (Fin n) (Fin n) ℚ) (cm : Fin n → ℚ)
    (Gm : List (Fin n → ℚ)) (c : Fin n → ℚ) (G : List (Fin n → ℚ)) : Bool :=
  (0 ≤ m && c = cm && G.take Gm.length = Gm : Bool) &&
    ProbZonotope.checkGenerators tol m S (G.drop Gm.length)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
