module

public import CORALean.NN.Layers.Operations.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The partial derivatives of a product

`productDerivative` holds at each operand the derivative of its product in that operand.

## Inputs
* `n` – number of products
* `x` – the operands
* `i` – a product

## Hypotheses
* none

## Conclusion
* both partial derivatives of the product `a_i b_i`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem productDerivative_hasDerivAt {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) : -- --- CONCL ---
    HasDerivAt (fun t => t * x (Fin.natAdd n i)) (productDerivative x (Fin.castAdd n i))
        (x (Fin.castAdd n i)) ∧
      HasDerivAt (fun t => x (Fin.castAdd n i) * t) (productDerivative x (Fin.natAdd n i))
        (x (Fin.natAdd n i)) := by -- --- PROOF ---
  simp only [productDerivative, Fin.addCases_left, Fin.addCases_right]
  exact ⟨by simpa using (hasDerivAt_id _).mul_const (x (Fin.natAdd n i)),
    by simpa using (hasDerivAt_id _).const_mul (x (Fin.castAdd n i))⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
