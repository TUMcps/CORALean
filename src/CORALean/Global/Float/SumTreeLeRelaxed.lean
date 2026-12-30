module

public import CORALean.Global.Float.SumTree
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A bound by a sum of magnitudes, relaxed

The outward error has room for magnitudes that are a little too small, since they are computed
themselves. A bound by the exact magnitudes gives the relaxed one.

## Inputs
* `κ` – names of the magnitudes
* `y` – magnitudes
* `r` – order of their sum
* `S` – bounded number
* `T` – slack

## Hypotheses
* `hy` – the magnitudes are not negative
* `hT` – the slack is not negative
* `h` – the number is at most the sum of the magnitudes

## Conclusion
* the number is at most the relaxed sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.le_relaxed {κ : Type} {y : κ → ℝ} (r : SumTree κ) {S T : ℝ} (hy : ∀ i, 0 ≤ y i)
    (hT : 0 ≤ T) (h : S ≤ (r.leaves.map y).sum) :
    S ≤ 1025 / 1024 * (r.leaves.map y).sum + T := by
  have h0 : 0 ≤ (r.leaves.map y).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact hy i)
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
