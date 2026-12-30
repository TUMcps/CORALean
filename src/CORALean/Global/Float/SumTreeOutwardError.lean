module

public import CORALean.Global.Float.OneAddPowLe
public import CORALean.Global.Float.SumTreeError
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# A number raised by the outward error holds the rounding of sums

Sums are computed to nearest in any order, fused or not, by a kernel that may flush to zero. Their
errors together are bounded from the computed sum `M` of all magnitudes:
`e = 2 (k + 4) u M + 4 N η`, itself computed to nearest. The factor 2 pays for the rounding of `M`,
of `e` and of adding `e` to a number `d` of the size of `M`, so the raised number holds the old one
and the errors of the sums. The sums are for example the center and all generators of a set, the
number its radius or an upper end.

## Inputs
* `α` – names of the sums
* `ι` – names of the terms
* `κ` – names of the magnitudes
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `k` – number of terms of a sum
* `N` – number of terms of all sums
* `x` – exact terms of each sum
* `s` – orders of the sums
* `v` – computed sums
* `y` – magnitudes
* `r` – order of the sum of the magnitudes
* `M` – computed sum of the magnitudes
* `e` – computed error
* `d` – number
* `d'` – computed raised number

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the sum has few enough terms for the formula
* `hv` – each sum is computed in its order
* `hs` – each has at most `k` terms
* `hN` – and all together at most `N`
* `hN1` – `N` is not 0
* `hM` – `M` is computed in the order `r`
* `hy` – the magnitudes are not negative
* `hr` – `r` has at most `k + 4` terms
* `hR` – and at most `4 N`
* `hxy` – the magnitudes bound the terms in sum, up to their own rounding
* `he` – `e` is `2 (k + 4) u M + 4 N η` up to its own rounding and a flush to zero
* `hM0` – `M` is not negative
* `hd` – the number is at most of the size of `M`
* `hd'` – `d'` is `d + e`, rounded

## Conclusion
* the raised number is at least the number plus the errors of the computed sums
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The errors of the sums, together. -/
private theorem aux_errors {α ι : Type} [Fintype α] {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {k N : ℕ}
    (hk : (k : ℝ) * u ≤ 1 / 1024) {x : α → ι → ℝ} {s : α → SumTree ι} {v : α → ℝ}
    (hv : ∀ a, (s a).IsComputed u η (x a) (v a)) (hs : ∀ a, (s a).leaves.length ≤ k)
    (hN : ∑ a, (s a).leaves.length ≤ N) (hN1 : 1 ≤ N) : -- --- CONCL ---
    ∑ a, |v a - ((s a).leaves.map (x a)).sum|
      ≤ 1024 / 1023 * (k * u) * ∑ a, ((s a).leaves.map fun i => |x a i|).sum
        + 1024 / 1023 * (2 * (N * η) - η) := by -- --- PROOF ---
  have hS : ∀ a, 0 ≤ ((s a).leaves.map fun i => |x a i|).sum := fun a =>
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; positivity)
  -- the error of one sum
  have h : ∀ a, |v a - ((s a).leaves.map (x a)).sum|
      ≤ 1024 / 1023 * (k * u) * ((s a).leaves.map fun i => |x a i|).sum
        + 1024 / 1023 * η * (2 * ((s a).leaves.length : ℝ) - 1) := fun a => by
    have c1 : ((s a).leaves.length : ℝ) ≤ k := by exact_mod_cast hs a
    have n1 : (1 : ℝ) ≤ (s a).leaves.length := by exact_mod_cast (s a).one_le_length_leaves
    have b1 : ((s a).leaves.length : ℝ) * u ≤ k * u := mul_le_mul_of_nonneg_right c1 hu
    have p1 := one_add_pow_le hu (j := (s a).leaves.length) (by linarith)
    have s1 : ((1 + u) ^ (s a).leaves.length - 1) * ((s a).leaves.map fun i => |x a i|).sum
        ≤ 1024 / 1023 * (k * u) * ((s a).leaves.map fun i => |x a i|).sum :=
      mul_le_mul_of_nonneg_right (by linarith) (hS a)
    have s2 : (2 * ((s a).leaves.length : ℝ) - 1) * η * (1 + u) ^ (s a).leaves.length
        ≤ (2 * ((s a).leaves.length : ℝ) - 1) * η * (1024 / 1023) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hη)
    have := SumTree.abs_computed_sub_le hu hη (hv a)
    linarith
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- all operations: one less than twice the terms for every sum
  have c2 : ∑ a, (2 * ((s a).leaves.length : ℝ) - 1) ≤ 2 * N - 1 := by
    have c3 : (∑ a, ((s a).leaves.length : ℝ)) ≤ N := by exact_mod_cast hN
    have c4 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rcases isEmpty_or_nonempty α with h0 | h0
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      linarith
    · have c5 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ]
      linarith
  have := mul_le_mul_of_nonneg_left c2 hη
  linarith

/-- The exact magnitudes from the computed ones. -/
private theorem aux_magnitude {κ : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {k N : ℕ}
    (hk : ((k : ℝ) + 4) * u ≤ 1 / 1024) {y : κ → ℝ} {r : SumTree κ} {M : ℝ}
    (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i) (hr : r.leaves.length ≤ k + 4)
    (hR : r.leaves.length ≤ 4 * N) : -- --- CONCL ---
    (r.leaves.map y).sum ≤ 1023 / 1022 * M + 9 * (N * η) := by -- --- PROOF ---
  have e := SumTree.abs_computed_sub_le hu hη hM
  rw [show (r.leaves.map fun i => |y i|) = r.leaves.map y from
    List.map_congr_left fun i _ => abs_of_nonneg (hy i)] at e
  have hY : 0 ≤ (r.leaves.map y).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact hy i)
  have n2 : (1 : ℝ) ≤ r.leaves.length := by exact_mod_cast r.one_le_length_leaves
  have c3 : (r.leaves.length : ℝ) ≤ k + 4 := by exact_mod_cast hr
  have c4 : (r.leaves.length : ℝ) ≤ 4 * N := by exact_mod_cast hR
  have b2 : (r.leaves.length : ℝ) * u ≤ (k + 4) * u := mul_le_mul_of_nonneg_right c3 hu
  have p2 := one_add_pow_le hu (j := r.leaves.length) (by linarith)
  have t2 : (r.leaves.length : ℝ) * η ≤ 4 * N * η := mul_le_mul_of_nonneg_right c4 hη
  have y1 : ((1 + u) ^ r.leaves.length - 1) * (r.leaves.map y).sum
      ≤ 1 / 1023 * (r.leaves.map y).sum := mul_le_mul_of_nonneg_right (by linarith) hY
  have y2 : (2 * (r.leaves.length : ℝ) - 1) * η * (1 + u) ^ r.leaves.length
      ≤ (2 * (r.leaves.length : ℝ) - 1) * η * (1024 / 1023) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hη)
  have T0 : 0 ≤ N * η := by positivity
  have := (abs_le.1 e).1
  linarith

/-- The raised number is at least the number plus twice the error, less the roundings. -/
private theorem aux_raise {u η T K M e d d' : ℝ} (hu : 0 ≤ u) (hu4 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (T0 : 0 ≤ T)     (hK : 0 ≤ K) (hM0 : 0 ≤ M)
    (he : 1023 / 1024 * (2 * (K * M) + 8 * (u * M) + 4 * T) - η ≤ e)
    (he0 : 0 ≤ e) (hd : |d| ≤ 2 * M + 64 * T)
    (hd' : |d' - (d + e)| ≤ u * |d + e| + η) : -- --- CONCL ---
    d + (1021 / 1024 * (2 * (K * M)) + 5 * (u * M) + 3.9 * T - 2 * η) ≤ d' := by -- --- PROOF ---
  have q0 : 0 ≤ K * M := by positivity
  have q1 : 0 ≤ u * M := by positivity
  have e0 := he0
  have g3 := (abs_le.1 hd').1
  have w3 : u * |d + e| ≤ 2 * (u * M) + 1 / 64 * T + 1 / 4096 * e := by
    have h1 := mul_le_mul_of_nonneg_left hd hu
    have h2 := mul_le_mul_of_nonneg_right hu4 e0
    have h3 := mul_le_mul_of_nonneg_right hu4 T0
    have h4 := mul_le_mul_of_nonneg_left
      ((abs_add_le d e).trans_eq (by rw [abs_of_nonneg e0])) hu
    linarith
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.add_sum_abs_computed_sub_le {α ι κ : Type} [Fintype α] {u η : ℝ} (hu : 0 ≤ u)
    (hη : 0 ≤ η) {k N : ℕ} (hk : ((k : ℝ) + 4) * u ≤ 1 / 1024) {x : α → ι → ℝ}
    {s : α → SumTree ι} {v : α → ℝ} (hv : ∀ a, (s a).IsComputed u η (x a) (v a))
    (hs : ∀ a, (s a).leaves.length ≤ k) (hN : ∑ a, (s a).leaves.length ≤ N) (hN1 : 1 ≤ N)
    {y : κ → ℝ} {r : SumTree κ} {M : ℝ} (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i)
    (hr : r.leaves.length ≤ k + 4) (hR : r.leaves.length ≤ 4 * N)
    (hxy : ∑ a, ((s a).leaves.map fun i => |x a i|).sum
      ≤ 1025 / 1024 * (r.leaves.map y).sum + 2 * N * η) {e d d' : ℝ}
    (he : 1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η ≤ e) (hM0 : 0 ≤ M)
    (hd : |d| ≤ 2 * M + 64 * N * η) (hd' : |d' - (d + e)| ≤ u * |d + e| + η) : -- --- CONCL ---
    d + ∑ a, |v a - ((s a).leaves.map (x a)).sum| ≤ d' := by -- --- PROOF ---
  have k0 : 0 ≤ (k : ℝ) * u := by positivity
  have hu4 : u ≤ 1 / 4096 := by linarith
  have T0 : 0 ≤ N * η := by positivity
  have t3 : η ≤ N * η := le_mul_of_one_le_left hη (by exact_mod_cast hN1)
  -- the errors of the sums, together, from the computed magnitudes
  have e1 := aux_errors hu hη (by linarith) hv hs hN hN1
  have y3 := aux_magnitude hu hη hk hM hy hr hR
  have s1 := mul_le_mul_of_nonneg_left (hxy.trans (by linarith :
    _ ≤ 1025 / 1024 * (1023 / 1022 * M) + 12 * (N * η))) k0
  have s2 : k * u * (12 * (N * η)) ≤ 1 / 1024 * (12 * (N * η)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- the computed error and the raised number
  have q := aux_raise (K := k * u) (T := N * η) hu hu4 hη T0 k0 hM0
    (he := by
      have : 2 * ((k : ℝ) + 4) * u * M = 2 * (k * u * M) + 8 * (u * M) := by ring
      linarith)
    (by
      have : 0 ≤ 2 * ((k : ℝ) + 4) * u * M := by positivity
      linarith)
    (by rwa [← mul_assoc]) hd'
  have q0 : 0 ≤ k * u * M := by positivity
  have q1 : 0 ≤ u * M := by positivity
  linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
