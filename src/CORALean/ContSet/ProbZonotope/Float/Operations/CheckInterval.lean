module

public import CORALean.ContSet.ProbZonotope.Float.Operations.Basic
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a box is that of the `m`-confidence zonotope of a probabilistic zonotope

The bounds are `c ∓ (Σ |Gm| + Σ |F|)` for witness generators `F` of `m² Σ`; the claimed largest
magnitude `s` of the bounds is `sup`'s value.

## Inputs
* `tol` – tolerance
* `m` – the confidence bound
* `S` – the covariance
* `cm` – center of the means
* `Gm` – generators of the means
* `F` – witness generators of `m² Σ`
* `lo` – lower bounds
* `hi` – upper bounds
* `s` – the claimed largest magnitude

## Output
* whether the box, and `s`, are those
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def ProbZonotope.checkInterval (tol m : ℚ) (S : Matrix (Fin n) (Fin n) ℚ) (cm : Fin n → ℚ)
    (Gm F : List (Fin n → ℚ)) (lo hi : Fin n → ℚ) (s : Option ℚ) : Bool :=
  let rad (i : Fin n) : ℚ := (Gm.map fun g => |g i|).sum + (F.map fun g => |g i|).sum
  (0 ≤ m && 0 ≤ tol &&
    (∀ i, |lo i - (cm i - rad i)| ≤ tol * (1 + rad i) ∧
      |hi i - (cm i + rad i)| ≤ tol * (1 + rad i)) &&
    s.all (fun s => (∀ i, |lo i| ≤ s ∧ |hi i| ≤ s) && (∃ i, |lo i| = s ∨ |hi i| = s)) : Bool) &&
    ProbZonotope.checkGenerators tol m S F

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
