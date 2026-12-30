module

public import CORALean.Global.Float.OneAddPowLe
public import CORALean.Global.Float.SumTreeError

@[expose] public section

/-!
# A computed sum is at most of the size of a computed sum of larger terms

Two sums are computed to nearest, each in an order of its own. If the sizes of the terms of the
first are in sum at most the terms of the second, the computed sums are ordered as well, up to a
factor 2 and the underflow.

## Inputs
* `ι` – names of the terms
* `κ` – names of the larger terms
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `N` – number of terms
* `x` – terms
* `y` – larger terms
* `s` – order of the sum
* `r` – order of the larger sum
* `d` – computed sum
* `M` – computed larger sum

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hd` – the sum is computed
* `hM` – the larger sum is computed
* `hy` – the larger terms are not negative
* `hs` – few enough terms
* `hr` – few enough larger terms
* `hsN` – at most `4 N` terms
* `hrN` – at most `4 N` larger terms
* `hM0` – the larger one is not negative
* `hxy` – the sizes of the terms are in sum at most the larger terms, up to rounding

## Conclusion
* the size of the computed sum is at most twice the larger one and the underflow
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.abs_computed_le_two_mul {ι κ : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {N : ℕ}
    {x : ι → ℝ} {y : κ → ℝ} {s : SumTree ι} {r : SumTree κ} {d M : ℝ}
    (hd : s.IsComputed u η x d) (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i)
    (hs : (s.leaves.length : ℝ) * u ≤ 1 / 1024)
    (hr : (r.leaves.length : ℝ) * u ≤ 1 / 1024) (hsN : s.leaves.length ≤ 4 * N)
    (hrN : r.leaves.length ≤ 4 * N) (hM0 : 0 ≤ M)
    (hxy : (s.leaves.map fun i => |x i|).sum
      ≤ 1025 / 1024 * (r.leaves.map y).sum + 2 * N * η) : -- --- CONCL ---
    |d| ≤ 2 * M + 64 * N * η := by -- --- PROOF ---
  -- the error of a computed sum, for either order
  have key : ∀ {τ : Type} {z : τ → ℝ} {t : SumTree τ} {v : ℝ}, t.IsComputed u η z v →
      (t.leaves.length : ℝ) * u ≤ 1 / 1024 → t.leaves.length ≤ 4 * N →
      |v - (t.leaves.map z).sum| ≤ 1 / 1023 * (t.leaves.map fun i => |z i|).sum + 9 * (N * η) := by
    intro τ z t v h hl hN
    have e := SumTree.abs_computed_sub_le hu hη h
    have h0 : 0 ≤ (t.leaves.map fun i => |z i|).sum :=
      List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; positivity)
    have n1 : (1 : ℝ) ≤ t.leaves.length := by exact_mod_cast t.one_le_length_leaves
    have c : (t.leaves.length : ℝ) ≤ 4 * N := by exact_mod_cast hN
    -- the growth is small
    have p := one_add_pow_le hu hl
    have b1 := mul_le_mul_of_nonneg_right
      (by linarith : (1 + u) ^ t.leaves.length - 1 ≤ 1 / 1023) h0
    have b2 := mul_le_mul_of_nonneg_left
      (by linarith : (1 + u) ^ t.leaves.length ≤ 1024 / 1023)
      (mul_nonneg (by linarith : 0 ≤ 2 * (t.leaves.length : ℝ) - 1) hη)
    have b3 := mul_le_mul_of_nonneg_right c hη
    have : 0 ≤ N * η := by positivity
    linarith
  have h1 := key hd hs hsN
  have h2 := key hM hr hrN
  rw [show (r.leaves.map fun i => |y i|) = r.leaves.map y from
    List.map_congr_left fun i _ => abs_of_nonneg (hy i)] at h2
  have h3 := (abs_le.1 h2).1
  -- the exact sum is at most the sum of its magnitudes
  have h4 : |(s.leaves.map x).sum| ≤ (s.leaves.map fun i => |x i|).sum := by
    induction s.leaves with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)
  have h5 := abs_sub_abs_le_abs_sub d (s.leaves.map x).sum
  have : 0 ≤ N * η := by positivity
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
