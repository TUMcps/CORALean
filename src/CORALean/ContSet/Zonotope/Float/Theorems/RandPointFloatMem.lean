module

public import CORALean.ContSet.Zonotope.Float.Operations.RandPointFloat
public import CORALean.ContSet.Zonotope.Real.Zonotope
public import CORALean.Global.Float.Instances.Real.Instances
public import CORALean.Global.Float.SumUpReal
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

/-!
# A random point lies in its zonotope

At `ℝ` the point of `Zonotope.randPointFloat` at factors in `[-1, 1]` lies in the zonotope.

## Inputs
* `n` – dimension
* `m` – number of generators
* `c` – center
* `G` – generators, one per column
* `b` – factors

## Hypotheses
* `b_le` – every factor lies in `[-1, 1]`

## Conclusion
* the point lies in the zonotope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.randPointFloat_mem {n m : ℕ} (c : Vec ℝ n) (G : Mat ℝ n m) (b : Vec ℝ m)
    (b_le : ∀ j, |b j| ≤ 1) : -- --- CONCL ---
    Zonotope.randPointFloat c G b ∈
      (⟨m, c, fun j i => G i j⟩ : Real.Zonotope (Fin n → ℝ)).toSet := by -- --- PROOF ---
  -- the factors are the coefficients
  refine ⟨b, b_le, funext fun i => ?_⟩
  change c i + dotUp (G i) b = (c + ∑ j, b j • fun i => G i j) i
  unfold dotUp
  rw [sumUp_real, Pi.add_apply, Finset.sum_apply]
  exact congrArg (c i + ·) (Finset.sum_congr rfl fun j _ => mul_comm (G i j) (b j))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
