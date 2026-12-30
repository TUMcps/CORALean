module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

@[expose] public section

/-!
# Whether new parameters are one step of SGD from the old ones, up to a tolerance

One step with momentum and weight decay: `m' = μ m + g + λ w`, `w' = w - lr m'`, computed over ℚ.

## Inputs
* `tol` – tolerance per entry
* `lr` – learning rate
* `μ` – momentum
* `lam` – weight decay
* `w` – parameters
* `g` – gradients
* `m` – momentum buffer before the step
* `w'` – claimed parameters
* `m'` – claimed buffer

## Output
* whether the claimed values are near the step
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NeuralNetwork.checkSgdStep (tol lr μ lam : ℚ) (w g m w' m' : Fin n → ℚ) : Bool :=
  (∀ i, |m' i - (μ * m i + g i + lam * w i)| ≤ tol ∧
    |w' i - (w i - lr * (μ * m i + g i + lam * w i))| ≤ tol : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
