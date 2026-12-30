module

public import CORALean.NN.Operations.CheckClose
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Numbers that pass the check are near their originals over the reals

## Inputs
* `rel` – relative tolerance
* `abs` – absolute tolerance
* `w` – the originals
* `w'` – the claimed values
* `i` – an entry

## Hypotheses
* `h` – the check passes

## Conclusion
* the value lies within `rel |w i| + abs` of its original
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeuralNetwork.checkClose_sound {rel abs : ℚ} {w w' : Fin n → ℚ}
    (h : NeuralNetwork.checkClose rel abs w w' = true) (i : Fin n) :
    |(w' i : ℝ) - w i| ≤ rel * |(w i : ℝ)| + abs := by
  simp only [NeuralNetwork.checkClose, decide_eq_true_eq] at h
  have := (Rat.cast_le (K := ℝ)).mpr (h i)
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_abs] at this
  exact this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
