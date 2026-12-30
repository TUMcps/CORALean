module

public import CORALean.Global.Float.SumTreeErrorLinear
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# What a backward pass loses at a linear layer

A row `λ` over the layer's output becomes `λ W` over its input and `λ b` in the constant, both
computed to nearest in any order. At every input within the sizes `m` the computed row and constant
differ from the exact ones by at most the sizes of `λ` times the shares `E` of the outputs, and what
the products lose by a flush to zero, however small `λ` is.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `n` – number of outputs of the layer
* `m'` – number of its inputs
* `W` – weights
* `b` – bias
* `lam` – row over the outputs
* `E` – shares of the outputs
* `m` – sizes of the inputs
* `s` – orders of the entries' sums
* `sb` – order of the constant's sum
* `lam'` – computed row over the inputs
* `o` – computed constant
* `x` – values that the layer reads

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hn` – few enough outputs for the formula
* `hE` – the share of an output holds `n` roundings of the sizes behind it
* `hs` – an entry sums the products of all outputs
* `hsb` – and so does the constant
* `hlam` – the row is computed
* `ho` – the constant is computed
* `hx` – the input is within its sizes

## Conclusion
* the computed row and constant are within the loss of the exact ones
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The error of one sum over the outputs. -/
private theorem aux_entry {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n : ℕ} (hn : (n : ℝ) * u ≤ 1 / 1024)
    {f : Fin n → ℝ} {s : SumTree (Fin n)} (hs : s.leaves.Perm Finset.univ.toList) {v : ℝ}
    (h : s.IsComputed u η f v) : -- --- CONCL ---
    |v - ∑ i, f i| ≤ 1024 / 1023 * (n * u) * (∑ i, |f i|) + 4 * n * η := by -- --- PROOF ---
  have hl : s.leaves.length = n := by simp [hs.length_eq]
  have key := SumTree.abs_computed_sub_le_linear hu hη hn h hl.le
  rw [(hs.map _).sum_eq, (hs.map _).sum_eq, Finset.sum_map_toList, Finset.sum_map_toList] at key
  have h3 : 0 ≤ (n : ℝ) * η := by positivity
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardBackwardLinear_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {n m' : ℕ}
    (hn : (n : ℝ) * u ≤ 1 / 1024) {W : Fin n → Fin m' → ℝ} {b lam E : Fin n → ℝ} {m : Fin m' → ℝ}
    (hE : ∀ i, 1024 / 1023 * (n * u) * ((∑ j, |W i j| * m j) + |b i|) ≤ E i)
    {s : Fin m' → SumTree (Fin n)} {sb : SumTree (Fin n)}
    (hs : ∀ j, (s j).leaves.Perm Finset.univ.toList) (hsb : sb.leaves.Perm Finset.univ.toList)
    {lam' : Fin m' → ℝ} {o : ℝ}
    (hlam : ∀ j, (s j).IsComputed u η (fun i => lam i * W i j) (lam' j))
    (ho : sb.IsComputed u η (fun i => lam i * b i) o) {x : Fin m' → ℝ}
    (hx : ∀ j, |x j| ≤ m j) : -- --- CONCL ---
    |((∑ j, lam' j * x j) + o) - ∑ i, lam i * ((∑ j, W i j * x j) + b i)|
      ≤ (∑ i, |lam i| * E i) + 4 * n * η * (∑ j, m j) + 4 * n * η := by -- --- PROOF ---
  -- the errors of the entries at the input, and of the constant
  have h : ((∑ j, lam' j * x j) + o) - ∑ i, lam i * ((∑ j, W i j * x j) + b i)
      = (∑ j, (lam' j - ∑ i, lam i * W i j) * x j) + (o - ∑ i, lam i * b i) := by
    have : ∑ i, lam i * ((∑ j, W i j * x j) + b i)
        = (∑ j, (∑ i, lam i * W i j) * x j) + ∑ i, lam i * b i := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [this]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 : ∀ j, |(lam' j - ∑ i, lam i * W i j) * x j|
      ≤ (1024 / 1023 * (n * u) * (∑ i, |lam i * W i j|) + 4 * n * η) * m j := fun j => by
    rw [abs_mul]
    exact mul_le_mul (aux_entry hu hη hn (hs j) (hlam j)) (hx j) (abs_nonneg _) (by positivity)
  have h2 := aux_entry hu hη hn hsb ho
  -- the relative errors, sorted by the outputs
  have h3 : 1024 / 1023 * (n * u) * ((∑ j, (∑ i, |lam i * W i j|) * m j) + ∑ i, |lam i * b i|)
      ≤ ∑ i, |lam i| * E i := by
    have : (∑ j, (∑ i, |lam i * W i j|) * m j) + ∑ i, |lam i * b i|
        = ∑ i, |lam i| * ((∑ j, |W i j| * m j) + |b i|) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, abs_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ = |lam i| * (1024 / 1023 * (n * u) * ((∑ j, |W i j| * m j) + |b i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hE i) (abs_nonneg _)
  -- the sum over the inputs
  have h4 : ∑ j, (1024 / 1023 * (n * u) * (∑ i, |lam i * W i j|) + 4 * n * η) * m j
      = 1024 / 1023 * (n * u) * (∑ j, (∑ i, |lam i * W i j|) * m j) + 4 * n * η * ∑ j, m j := by
    rw [Finset.mul_sum _ _ (1024 / 1023 * (n * u)), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h5 : |∑ j, (lam' j - ∑ i, lam i * W i j) * x j|
      ≤ ∑ j, (1024 / 1023 * (n * u) * (∑ i, |lam i * W i j|) + 4 * n * η) * m j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 j)
  rw [h4] at h5
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
