module

public import CORALean.Global.Float.OneAddPowLe
public import CORALean.Global.Float.SumTreeError

@[expose] public section

/-!
# The error of a sum of at most `k` terms, linear in `k`

The bound of `SumTree.abs_computed_sub_le` with little more than `k u` in front of the magnitudes,
for a sum that has few enough terms.

## Inputs
* `ι` – names of the terms
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `k` – number of terms, at most
* `x` – exact terms
* `s` – order of the sum
* `v` – computed sum

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – few enough terms
* `h` – the sum is computed in its order
* `hs` – it has at most `k` terms

## Conclusion
* bound of the error
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.abs_computed_sub_le_linear {ι : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {k : ℕ}
    (hk : (k : ℝ) * u ≤ 1 / 1024) {x : ι → ℝ} {s : SumTree ι} {v : ℝ} (h : s.IsComputed u η x v)
    (hs : s.leaves.length ≤ k) : -- --- CONCL ---
    |v - (s.leaves.map x).sum| ≤ 1024 / 1023 * (k * u) * (s.leaves.map fun i => |x i|).sum
      + 1024 / 1023 * (2 * k - 1) * η := by -- --- PROOF ---
  have key := SumTree.abs_computed_sub_le hu hη h
  have n1 : (1 : ℝ) ≤ s.leaves.length := by exact_mod_cast s.one_le_length_leaves
  have nk : (s.leaves.length : ℝ) ≤ k := by exact_mod_cast hs
  have nu := mul_le_mul_of_nonneg_right nk hu
  -- the growth of the roundings
  have p := one_add_pow_le hu (nu.trans hk)
  have h0 : 0 ≤ (s.leaves.map fun i => |x i|).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; positivity)
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith : (1 + u) ^ s.leaves.length - 1 ≤ 1024 / 1023 * (k * u)) h0
  have h2 := mul_le_mul_of_nonneg_left
    (by linarith : (1 + u) ^ s.leaves.length ≤ 1024 / 1023)
    (mul_nonneg (by linarith : 0 ≤ 2 * (s.leaves.length : ℝ) - 1) hη)
  have h3 := mul_le_mul_of_nonneg_right nk hη
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
