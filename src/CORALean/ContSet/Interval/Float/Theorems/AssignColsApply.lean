module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Theorems.AssignApply

@[expose] public section

/-!
# The columns of `Interval.assignCols`

## Inputs
* `idx` – the columns replaced
* `I` – interval matrix
* `V` – the new columns
* `i` – row

## Hypotheses
* `h` – `idx` is injective

## Conclusion
* column `idx k` of the result is column `k` of the values, every column that no index names is
  that of the argument
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} {r n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.assignCols_apply (idx : Fin m → Fin n) (h : Function.Injective idx)
    (I : Interval (Mat 𝕋 r n)) (V : Interval (Mat 𝕋 r m)) (i : Fin r) :
    (∀ k, (I.assignCols idx V).inf i (idx k) = V.inf i k) ∧
      ∀ j, (∀ k, idx k ≠ j) → (I.assignCols idx V).inf i j = I.inf i j := by
  -- row by row it is `assign`
  exact ⟨fun k => ((Interval.assign_apply idx h _ _).1 k).1,
    fun j hj => ((Interval.assign_apply idx h _ _).2 j hj).1⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
