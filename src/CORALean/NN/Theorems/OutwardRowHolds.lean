module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeOutwardError
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# A computed constraint keeps every point of the exact one

A constraint `Σ C_l β_l ≤ D` on factors in `[-1, 1]` is computed in floating point: each entry and
the offset are sums to nearest in any order. Raised by the outward error of all their sizes, the
offset pays for the entries as well, since an entry moves the row by at most its error. No factors
that satisfy the exact constraint are lost: the rows of a ReLU and those on rescaled factors.

## Inputs
* `ι` – names of the terms
* `κ` – names of the magnitudes
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of factors
* `k` – number of terms of a sum
* `N` – number of terms of all sums
* `x₀` – exact terms of the offset
* `x` – exact terms of the entries
* `s₀` – order of the offset's sum
* `s` – orders of the entries' sums
* `d` – computed offset before it is raised
* `C'` – computed entries
* `y` – magnitudes
* `r` – order of the sum of the magnitudes
* `M` – computed sum of the magnitudes
* `e` – computed error
* `d'` – computed raised offset
* `β` – factors

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the sums have few enough terms for the formula
* `hd` – the offset is computed
* `hC` – the entries are computed
* `hs₀` – the offset has at most `k` terms
* `hs` – and so has each entry
* `hN` – all together have at most `N`
* `hM` – `M` is computed in the order `r`
* `hy` – the magnitudes are not negative
* `hr` – `r` has at most `k + 4` terms
* `hR` – and at most `4 N`
* `hxy` – the magnitudes bound the terms of the offset and of all entries in sum, up to
  their own rounding
* `he` – `e` is `2 (k + 4) u M + 4 N η` up to its own rounding and a flush to zero
* `hM0` – `M` is not negative
* `hd'` – `d'` is `d + e`, rounded
* `hβ` – the factors are in `[-1, 1]`
* `h` – they satisfy the exact constraint

## Conclusion
* they satisfy the computed constraint
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardRow_holds {ι κ : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q k N : ℕ}
    (hk : ((k : ℝ) + 4) * u ≤ 1 / 1024) {x₀ : ι → ℝ} {x : Fin q → ι → ℝ} {s₀ : SumTree ι}
    {s : Fin q → SumTree ι} {d : ℝ} {C' : Fin q → ℝ} (hd : s₀.IsComputed u η x₀ d)
    (hC : ∀ l, (s l).IsComputed u η (x l) (C' l)) (hs₀ : s₀.leaves.length ≤ k)
    (hs : ∀ l, (s l).leaves.length ≤ k)
    (hN : s₀.leaves.length + ∑ l, (s l).leaves.length ≤ N) {y : κ → ℝ} {r : SumTree κ} {M : ℝ}
    (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i) (hr : r.leaves.length ≤ k + 4)
    (hR : r.leaves.length ≤ 4 * N)
    (hxy : (s₀.leaves.map fun i => |x₀ i|).sum + ∑ l, ((s l).leaves.map fun i => |x l i|).sum
      ≤ 1025 / 1024 * (r.leaves.map y).sum + 2 * N * η) {e d' : ℝ}
    (he : 1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η ≤ e) (hM0 : 0 ≤ M)
    (hd' : |d' - (d + e)| ≤ u * |d + e| + η) {β : Fin q → ℝ} (hβ : ∀ l, |β l| ≤ 1)
    (h : ∑ l, ((s l).leaves.map (x l)).sum * β l ≤ (s₀.leaves.map x₀).sum) : -- --- CONCL ---
    ∑ l, C' l * β l ≤ d' := by -- --- PROOF ---
  have l0 := s₀.one_le_length_leaves
  have hS : ∀ l, 0 ≤ ((s l).leaves.map fun i => |x l i|).sum := fun l =>
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; positivity)
  -- the computed offset is of the size of the magnitudes
  have hl : ∀ i : ℕ, i ≤ k + 4 → (i : ℝ) * u ≤ 1 / 1024 := fun i hi =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hu).trans hk
  have hdM := SumTree.abs_computed_le_two_mul (N := N) hu hη hd hM hy (hl _ (by omega)) (hl _ hr)
    (by omega) hR hM0 ((le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hS l)).trans hxy)
  -- the raised offset pays for the rounding of all sums
  have key := SumTree.add_sum_abs_computed_sub_le (α := Option (Fin q))
    (s := fun a => a.elim s₀ s) (x := fun a => a.elim x₀ x) (v := fun a => a.elim d C') hu hη hk
    (Option.rec hd hC) (Option.rec hs₀ hs) (by rwa [Fintype.sum_option]) (by omega) hM hy hr hR
    (by rwa [Fintype.sum_option]) he hM0 hdM hd'
  rw [Fintype.sum_option] at key
  simp only [Option.elim] at key
  -- the entries move the row by at most their errors
  have h1 : ∑ l, C' l * β l ≤ ∑ l, ((s l).leaves.map (x l)).sum * β l
      + ∑ l, |C' l - ((s l).leaves.map (x l)).sum| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h2 := (le_abs_self _).trans (abs_mul (C' l - ((s l).leaves.map (x l)).sum) (β l)).le
    have h3 := h2.trans (mul_le_of_le_one_right (abs_nonneg _) (hβ l))
    linarith
  have h2 := (abs_le.1 (le_refl |d - (s₀.leaves.map x₀).sum|)).1
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
