module

public import CORALean.NN.Operations.CheckSgdStep
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Parameters that pass the check are a step of SGD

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
* `i` – an entry

## Hypotheses
* `h` – the check passes

## Conclusion
* the claimed buffer and parameters lie within `tol` of the step over the reals
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeuralNetwork.checkSgdStep_sound {tol lr μ lam : ℚ} {w g m w' m' : Fin n → ℚ}
    (h : NeuralNetwork.checkSgdStep tol lr μ lam w g m w' m' = true) (i : Fin n) :
    |(m' i : ℝ) - (μ * m i + g i + lam * w i)| ≤ tol ∧
      |(w' i : ℝ) - (w i - lr * (μ * m i + g i + lam * w i))| ≤ tol := by
  simp only [NeuralNetwork.checkSgdStep, decide_eq_true_eq] at h
  exact_mod_cast h i

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
