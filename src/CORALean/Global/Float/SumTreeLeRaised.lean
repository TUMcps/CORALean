module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeLeRelaxed
public import CORALean.Global.Float.SumTreeOutwardError

@[expose] public section

/-!
# A computed sum raised by the outward error is at least the exact one

For a sum computed to nearest in any order, `v + e` with `e = 2 (k + 4) u M + 4 N η` from the
computed sizes `M` is an upper bound of the exact sum, all of it in floating point. A lower bound is
the upper bound of the negated terms: the ends of a set, a row of the output, a sum of constants.

## Inputs
* `ι` – names of the terms
* `κ` – names of the magnitudes
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `k` – number of terms
* `N` – number of operations
* `x` – exact terms
* `s` – order of their sum
* `v` – computed sum
* `y` – magnitudes
* `r` – order of the sum of the magnitudes
* `M` – computed sum of the magnitudes
* `e` – computed error
* `v'` – computed raised sum

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the sum has few enough terms for the formula
* `hv` – `v` is computed in the order `s`
* `hs` – `s` has at most `k` terms
* `hN` – and at most `N`
* `hM` – `M` is computed in the order `r`
* `hy` – the magnitudes are not negative
* `hr` – `r` has at most `k + 4` terms
* `hR` – and at most `4 N`
* `hxy` – the magnitudes bound the terms in sum
* `he` – `e` is `2 (k + 4) u M + 4 N η` up to its own rounding and a flush to zero
* `hM0` – `M` is not negative
* `hv'` – `v'` is `v + e`, rounded

## Conclusion
* the exact sum is at most the raised one
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.sum_le_raised {ι κ : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {k N : ℕ}
    (hk : ((k : ℝ) + 4) * u ≤ 1 / 1024) {x : ι → ℝ} {s : SumTree ι} {v : ℝ}
    (hv : s.IsComputed u η x v) (hs : s.leaves.length ≤ k) (hN : s.leaves.length ≤ N) {y : κ → ℝ}
    {r : SumTree κ} {M : ℝ} (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i)
    (hr : r.leaves.length ≤ k + 4) (hR : r.leaves.length ≤ 4 * N)
    (hxy : (s.leaves.map fun i => |x i|).sum ≤ (r.leaves.map y).sum) {e v' : ℝ}
    (he : 1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η ≤ e) (hM0 : 0 ≤ M)
    (hv' : |v' - (v + e)| ≤ u * |v + e| + η) : -- --- CONCL ---
    (s.leaves.map x).sum ≤ v' := by -- --- PROOF ---
  -- few enough terms for the growth
  have hl : ∀ i : ℕ, i ≤ k + 4 → (i : ℝ) * u ≤ 1 / 1024 := fun i hi =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hu).trans hk
  have hd := SumTree.abs_computed_le_two_mul (N := N) hu hη hv hM hy (hl _ (by omega)) (hl _ hr)
    (by omega) hR hM0 (r.le_relaxed hy (by positivity) hxy)
  -- the family of this one sum
  have key := SumTree.add_sum_abs_computed_sub_le (α := Unit) (s := fun _ => s) (x := fun _ => x)
    (v := fun _ => v) hu hη hk (fun _ => hv) (fun _ => hs) (by simpa using hN)
    (s.one_le_length_leaves.trans hN) hM hy hr hR
    (r.le_relaxed hy (by positivity) (by simpa using hxy)) he hM0 hd hv'
  simp only [Finset.univ_unique, Finset.sum_singleton] at key
  have := (abs_le.1 (le_refl |v - (s.leaves.map x).sum|)).1
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
