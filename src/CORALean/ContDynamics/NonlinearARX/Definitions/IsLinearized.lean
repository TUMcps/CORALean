module

public import CORALean.ContDynamics.NonlinearARX.Operations.Feed
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# The linearized recursion of the windows

What CORA's general output model of a nonlinear ARX model describes: the deviation of the window
from the nominal one under deviations of the inputs, with the linearization error of every step.

## Inputs
* `A` – Jacobians by the window
* `J` – Jacobians by the inputs
* `e` – deviations of the windows
* `d` – deviations of the inputs
* `l` – linearization errors

## Output
* `e` follows the linearized step at every time point
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix

variable {q m p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The deviations `e` of the windows of runs near the nominal one, to first order: from the
deviations `d` of the inputs and the linearization errors `l`, through the Jacobians `A` and `J`. -/
def NonlinearARX.IsLinearized (A : ℕ → Mat ℝ (p * q) (p * q)) (J : ℕ → Mat ℝ (p * q) ((p + 1) * m))
    (e : ℕ → Vec ℝ (p * q)) (d : ℕ → Vec ℝ m) (l : ℕ → Vec ℝ q) : Prop :=
  ∀ t, e (t + 1) = A t *ᵥ e t + J t *ᵥ NonlinearARX.feed p d t
    + fun s => if (finProdFinEquiv.symm s).1.val + 1 = p then l t (finProdFinEquiv.symm s).2 else 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
