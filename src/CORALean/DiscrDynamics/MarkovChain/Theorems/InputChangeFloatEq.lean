module

public import CORALean.DiscrDynamics.MarkovChain.Operations.InputChangeFloat
public import CORALean.DiscrDynamics.MarkovChain.Operations.Gamma
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The weights that run are `Gamma`

At `ℝ`, `MarkovChain.inputChangeFloat` is `MarkovChain.gamma`, the input-to-input weights
normalized by column, for a positive `gamma`.

## Inputs
* `g` – gamma
* `i` – row
* `j` – column

## Hypotheses
* `g_pos` – gamma is positive

## Conclusion
* the two agree
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.inputChangeFloat_eq {g : ℝ} (g_pos : 0 < g) (i j : Fin m) : -- --- CONCL ---
    MarkovChain.inputChangeFloat m g i j = MarkovChain.gamma m g i j := by -- --- PROOF ---
  -- repeated addition of one counts
  have count : ∀ k : ℕ,
      (List.range k).foldl (fun a _ => addUp a one) (zero : ℝ) = k := fun k => by
    induction k with
    | zero => exact Nat.cast_zero.symm
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih]
      exact (Nat.cast_succ k).symm
  -- the square of the difference of the indices
  have square : ∀ a b : Fin m, (((((a : ℤ) - (b : ℤ)).natAbs ^ 2 : ℕ) : ℝ))
      = (((a : ℕ) - (b : ℕ) : ℝ) ^ 2) := fun a b => by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    push_cast
    rfl
  -- the sum of the column
  have column : ∀ w : Fin m → ℝ,
      (List.finRange m).foldr (fun k acc => addUp (w k) acc) (zero : ℝ) = ∑ k, w k := fun w => by
    rw [Fin.sum_univ_def, List.sum_eq_foldr, List.foldr_map]
    rfl
  -- the weights are positive, so the column is normalized
  have pos : ∑ k : Fin m, 1 / ((((k : ℕ) - (j : ℕ) : ℝ)) ^ 2 + g) ≠ 0 :=
    (Finset.sum_pos (fun k _ => by positivity) ⟨j, Finset.mem_univ j⟩).ne'
  simp only [MarkovChain.inputChangeFloat, MarkovChain.gamma, count, column, if_pos pos]
  change 1 / (_ + g) / (∑ k : Fin m, 1 / (_ + g)) = _
  simp only [square]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
