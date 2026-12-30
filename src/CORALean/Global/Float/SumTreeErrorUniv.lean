module

public import CORALean.Global.Float.SumTreeErrorLinear
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The error of a computed sum over all terms

A sum over all names of a finite type, computed to nearest in any order, differs from the exact one
by at most a share of the sizes that grows linearly with the number of terms.

## Inputs
* `ι` – names of the terms
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `x` – exact terms
* `s` – order of the sum
* `v` – computed sum

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hs` – the sum has every term once
* `h` – `v` is computed in the order `s`
* `hk` – the sum has few enough terms

## Conclusion
* the error is linear in the number of terms, up to a factor `1024 / 1023`
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.abs_computed_sub_le_univ {ι : Type} [Fintype ι] {u η : ℝ} (hu : 0 ≤ u)
    (hη : 0 ≤ η) {x : ι → ℝ} {s : SumTree ι}
    (hs : s.leaves.Perm Finset.univ.toList) {v : ℝ} (h : s.IsComputed u η x v)
    (hk : (Fintype.card ι : ℝ) * u ≤ 1 / 1024) : -- --- CONCL ---
    |v - ∑ i, x i| ≤ 1024 / 1023 * (Fintype.card ι * u) * ∑ i, |x i|
      + 1024 / 1023 * (2 * Fintype.card ι - 1) * η := by -- --- PROOF ---
  have hl : s.leaves.length = Fintype.card ι := by rw [hs.length_eq, Finset.length_toList]; rfl
  have key := SumTree.abs_computed_sub_le_linear hu hη hk h hl.le
  rwa [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at key

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
