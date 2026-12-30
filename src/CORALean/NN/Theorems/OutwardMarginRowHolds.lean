module

public import CORALean.Global.Float.SumTreeComputedLe
public import CORALean.Global.Float.SumTreeOutwardError
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The computed row of the unsafe set keeps every point of the exact one

A row of the unsafe set is `Σ C_l β_l ≤ D + R + m` on factors in `[-1, 1]`: `D` comes from the
offset and the center, `R` from the radius of the output, and `m` is a margin. To nearest, the
margin is added first, then the radius; then two errors are added, that of these additions by the
size of their result, and that of all sums. If `D` and `R` cancel, the result is small and the
rounding of `D + m` is not: one term of room in the second error pays for it.

## Inputs
* `ι` – names of the terms
* `κ` – names of the magnitudes
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `q` – number of factors
* `k` – number of terms of a sum
* `N` – number of terms of all sums
* `x₀` – exact terms of `D`
* `x₁` – exact terms of `R`
* `x` – exact terms of the entries
* `s₀` – order of `D`
* `s₁` – order of `R`
* `s` – orders of the entries
* `d₀` – computed `D`
* `ρ` – computed `R`
* `C'` – computed entries
* `y` – magnitudes
* `r` – order of the sum of the magnitudes
* `M` – computed sum of the magnitudes
* `m` – margin
* `d₁` – computed offset with the margin
* `d₂` – computed offset with the radius
* `M₃` – computed size of this offset and the margin
* `e₃` – computed error of the two additions
* `d₃` – computed offset with this error
* `e` – computed error of all sums
* `d₄` – computed offset of the row
* `β` – factors

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hk` – the sums have few enough terms for the formula
* `hNu` – all sums together have few enough terms
* `hd₀` – `d₀` is computed
* `hρ` – `ρ` is computed
* `hC` – the entries are computed
* `hs₀` – `D` has at most `k` terms
* `hs₁` – and so has `R`
* `hs` – and so has each entry
* `hN` – all together have at most `N`
* `hM` – `M` is computed in the order `r`
* `hy` – the magnitudes are not negative
* `hr` – `r` has at most `k + 4` terms
* `hR` – and at most `4 N`
* `hxy` – the magnitudes bound all terms in sum, up to their own rounding
* `hM0` – `M` is not negative
* `hm` – the margin is not negative
* `hd₁` – `d₁` is rounded
* `hd₂` – `d₂` is rounded
* `hM₃` – `M₃` is rounded
* `he₃` – `e₃` is `2 (3 + 4) u M₃ + 12 η`, up to its own rounding and a flush to zero
* `hd₃` – `d₃` is rounded
* `he` – `e` is `2 (k + 5) u M + 4 N η`, up to its own rounding and a flush to zero
* `hd₄` – `d₄` is rounded
* `hβ` – the factors are in `[-1, 1]`
* `h` – they satisfy the exact row

## Conclusion
* they satisfy the computed row
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The raise by the margin's own error pays for the additions of the margin and of the radius. -/
private theorem aux_first {u η m ρ d₀ d₁ d₂ M₃ e₃ d₃ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096)
    (hη : 0 ≤ η) (hm : 0 ≤ m) (h₁ : |d₁ - (d₀ + m)| ≤ u * |d₀ + m| + η)
    (h₂ : |d₂ - (d₁ + ρ)| ≤ u * |d₁ + ρ| + η)
    (hM₃ : |M₃ - (|d₂| + m)| ≤ u * |(|d₂| + m)| + η)
    (he₃ : 1023 / 1024 * (2 * (3 + 4) * u * M₃ + 4 * 3 * η) - η ≤ e₃)
    (h₃ : |d₃ - (d₂ + e₃)| ≤ u * |d₂ + e₃| + η) : -- --- CONCL ---
    d₀ + m + ρ - u * |d₀| + 2 * (u * |d₂|) + u * m + 6 * η ≤ d₃ ∧
      |d₀ + m + ρ - d₂| ≤ u * |d₀| + u * m + 2 * (u * |d₂|) + 3 * η := by -- --- PROOF ---
  have D := abs_nonneg d₂
  have uD := mul_le_mul_of_nonneg_right hu1 D
  have uD0 := mul_nonneg hu D
  have um := mul_le_mul_of_nonneg_right hu1 hm
  have um0 := mul_nonneg hu hm
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  rw [abs_of_nonneg (by linarith : 0 ≤ |d₂| + m)] at hM₃
  -- the first raise from below
  have k1 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hM₃).1] :
    4095 / 4096 * (|d₂| + m) - η ≤ M₃) hu
  have k2 : 27 / 2 * (u * |d₂|) + 27 / 2 * (u * m) + 21 / 2 * η ≤ e₃ := by linarith
  have k3 := mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ e₃)
  -- the three additions
  have a1 := mul_le_mul_of_nonneg_left (abs_add_le d₀ m) hu
  rw [abs_of_nonneg hm] at a1
  have a2 : |d₁ + ρ| ≤ 2 * |d₂| + 2 * η := by
    have h := abs_sub_abs_le_abs_sub (d₁ + ρ) d₂
    rw [abs_sub_comm] at h
    have := mul_le_mul_of_nonneg_right hu1 (abs_nonneg (d₁ + ρ))
    linarith
  have a3 := mul_le_mul_of_nonneg_left a2 hu
  have a4 := mul_le_mul_of_nonneg_left (abs_add_le d₂ e₃) hu
  rw [abs_of_nonneg (by linarith : 0 ≤ e₃)] at a4
  have q1 := abs_le.1 h₁
  have q2 := abs_le.1 h₂
  exact ⟨by linarith [(abs_le.1 h₃).1], abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The second raise pays for its own addition and for the rest of the first. -/
private theorem aux_second {u η m ρ d₀ d₂ d₃ d₄ e e₁ E : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096)
    (hη : 0 ≤ η) (hm : 0 ≤ m)
    (h₃ : d₀ + m + ρ - u * |d₀| + 2 * (u * |d₂|) + u * m + 6 * η ≤ d₃)
    (h₂ : |d₀ + m + ρ - d₂| ≤ u * |d₀| + u * m + 2 * (u * |d₂|) + 3 * η) (he₁ : 0 ≤ e₁)
    (he : e₁ + 3 * (u * e₁) + 4 * (u * (u * |d₀|)) - η ≤ e)
    (h₄ : |d₄ - (d₃ + e)| ≤ u * |d₃ + e| + η)
    (hE : E ≤ e₁ - (u * |d₀ + e₁| + η)) : -- --- CONCL ---
    d₀ + m + ρ + E ≤ d₄ := by -- --- PROOF ---
  obtain ⟨L, hL⟩ : ∃ L, L = d₀ + m + ρ - u * |d₀| + 2 * (u * |d₂|) + u * m + 6 * η := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = e₁ + 3 * (u * e₁) + 4 * (u * (u * |d₀|)) - η := ⟨_, rfl⟩
  rw [← hL] at h₃
  rw [← hf] at he
  have x0 := mul_nonneg hu (abs_nonneg d₀)
  have x1 := mul_nonneg hu x0
  have x2 := mul_nonneg hu (abs_nonneg d₂)
  have x3 := mul_nonneg hu hm
  have x4 := mul_nonneg hu he₁
  have x5 := mul_nonneg hu hη
  -- the sum grows with its parts, its rounding included
  have h5 : L + f - u * |L| - u * |f| - η ≤ d₄ := by
    have a : |d₃ + e| ≤ |L| + |f| + (d₃ + e - (L + f)) := by
      have h := abs_add_three L f (d₃ + e - (L + f))
      rwa [show L + f + (d₃ + e - (L + f)) = d₃ + e by ring,
        abs_of_nonneg (by linarith : 0 ≤ d₃ + e - (L + f))] at h
    have b := mul_le_mul_of_nonneg_left a hu
    have c := mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ d₃ + e - (L + f))
    linarith [(abs_le.1 h₄).1]
  -- the sizes of the two parts
  have hL1 : |L| ≤ |d₂| + 2 * (u * |d₀|) + 4 * (u * |d₂|) + 2 * (u * m) + 9 * η := by
    have h := abs_le.1 h₂
    have h' := abs_le.1 (le_refl |d₂|)
    rw [hL]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hf1 : |f| ≤ e₁ + 3 * (u * e₁) + 4 * (u * (u * |d₀|)) + η := by
    rw [hf]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have b1 := mul_le_mul_of_nonneg_left hL1 hu
  have b2 := mul_le_mul_of_nonneg_left hf1 hu
  have c1 := mul_le_mul_of_nonneg_right hu1 x2
  have c2 := mul_le_mul_of_nonneg_right hu1 x3
  have c3 := mul_le_mul_of_nonneg_right hu1 x4
  have c4 := mul_le_mul_of_nonneg_right hu1 x1
  have c5 := mul_le_mul_of_nonneg_right hu1 hη
  have g : u * |d₀| - u * e₁ ≤ u * |d₀ + e₁| := by
    have h := abs_sub_abs_le_abs_add d₀ e₁
    rw [abs_of_nonneg he₁] at h
    have := mul_le_mul_of_nonneg_left h hu
    linarith
  linarith

/-- One term more in the formula pays for the roundings of the raises. -/
private theorem aux_room {u η k N M D e : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hk0 : 0 ≤ k) (hN : 1 ≤ N)
    (hk : (k + 5) * u ≤ 1 / 1024) (hNu : N * u ≤ 1 / 32) (hM : 0 ≤ M)
    (hD : D ≤ 2 * M + 64 * (N * η))
    (he : 1023 / 1024 * (2 * (k + 5) * u * M + 4 * N * η) - η ≤ e) : -- --- CONCL ---
    0 ≤ 1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η ∧
      1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η
        + 3 * (u * (1023 / 1024 * (2 * (k + 4) * u * M + 4 * N * η) - η))
        + 4 * (u * (u * D)) - η ≤ e := by -- --- PROOF ---
  have hu1 : u ≤ 1 / 4096 := by linarith [mul_nonneg hk0 hu]
  have uM := mul_nonneg hu hM
  have kM := mul_nonneg hk0 uM
  have Nη := le_mul_of_one_le_left hη hN
  have a1 := mul_le_mul_of_nonneg_right hk uM
  have a2 := mul_le_mul_of_nonneg_right hNu hη
  have a3 := mul_le_mul_of_nonneg_left hD (mul_nonneg hu hu)
  have a4 := mul_le_mul_of_nonneg_right hu1 uM
  have a5 := mul_le_mul_of_nonneg_left a2 hu
  have a6 := mul_le_mul_of_nonneg_right hu1 hη
  have a7 := mul_nonneg hu hη
  exact ⟨by linarith, by linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardMarginRow_holds {ι κ : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) {q k N : ℕ}
    (hk : ((k : ℝ) + 5) * u ≤ 1 / 1024) (hNu : (N : ℝ) * u ≤ 1 / 32) {x₀ x₁ : ι → ℝ}
    {x : Fin q → ι → ℝ} {s₀ s₁ : SumTree ι} {s : Fin q → SumTree ι} {d₀ ρ : ℝ} {C' : Fin q → ℝ}
    (hd₀ : s₀.IsComputed u η x₀ d₀) (hρ : s₁.IsComputed u η x₁ ρ)
    (hC : ∀ l, (s l).IsComputed u η (x l) (C' l)) (hs₀ : s₀.leaves.length ≤ k)
    (hs₁ : s₁.leaves.length ≤ k) (hs : ∀ l, (s l).leaves.length ≤ k)
    (hN : s₀.leaves.length + (s₁.leaves.length + ∑ l, (s l).leaves.length) ≤ N) {y : κ → ℝ}
    {r : SumTree κ} {M : ℝ} (hM : r.IsComputed u η y M) (hy : ∀ i, 0 ≤ y i)
    (hr : r.leaves.length ≤ k + 4) (hR : r.leaves.length ≤ 4 * N)
    (hxy : (s₀.leaves.map fun i => |x₀ i|).sum + ((s₁.leaves.map fun i => |x₁ i|).sum
        + ∑ l, ((s l).leaves.map fun i => |x l i|).sum)
      ≤ 1025 / 1024 * (r.leaves.map y).sum + 2 * N * η) (hM0 : 0 ≤ M)
    {m d₁ d₂ M₃ e₃ d₃ e d₄ : ℝ} (hm : 0 ≤ m) (hd₁ : |d₁ - (d₀ + m)| ≤ u * |d₀ + m| + η)
    (hd₂ : |d₂ - (d₁ + ρ)| ≤ u * |d₁ + ρ| + η)
    (hM₃ : |M₃ - (|d₂| + m)| ≤ u * |(|d₂| + m)| + η)
    (he₃ : 1023 / 1024 * (2 * (3 + 4) * u * M₃ + 4 * 3 * η) - η ≤ e₃)
    (hd₃ : |d₃ - (d₂ + e₃)| ≤ u * |d₂ + e₃| + η)
    (he : 1023 / 1024 * (2 * ((k : ℝ) + 5) * u * M + 4 * N * η) - η ≤ e)
    (hd₄ : |d₄ - (d₃ + e)| ≤ u * |d₃ + e| + η) {β : Fin q → ℝ} (hβ : ∀ l, |β l| ≤ 1)
    (h : ∑ l, ((s l).leaves.map (x l)).sum * β l
      ≤ (s₀.leaves.map x₀).sum + (s₁.leaves.map x₁).sum + m) : -- --- CONCL ---
    ∑ l, C' l * β l ≤ d₄ := by -- --- PROOF ---
  have k0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hu
  have l0 := s₀.one_le_length_leaves
  have S0 : ∀ {t : SumTree ι} {z : ι → ℝ}, 0 ≤ (t.leaves.map fun i => |z i|).sum := fun {_ _} =>
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; positivity)
  -- the computed offset is of the size of the magnitudes
  have hl : ∀ i : ℕ, i ≤ k + 4 → (i : ℝ) * u ≤ 1 / 1024 := fun i hi =>
    (mul_le_mul_of_nonneg_right (by
      have : (i : ℝ) ≤ k + 4 := by exact_mod_cast hi
      linarith) hu).trans hk
  have hdM := SumTree.abs_computed_le_two_mul (N := N) hu hη hd₀ hM hy (hl _ (by omega)) (hl _ hr)
    (by omega) hR hM0 ((le_add_of_nonneg_right
      (add_nonneg S0 (Finset.sum_nonneg fun l _ => S0))).trans hxy)
  obtain ⟨r1, r2⟩ := aux_room (D := |d₀|) hu hη (Nat.cast_nonneg k)
    (by exact_mod_cast (by omega : 1 ≤ N)) hk hNu hM0 (by rwa [← mul_assoc]) he
  -- the errors of all sums, together
  have key := SumTree.add_sum_abs_computed_sub_le (α := Option (Option (Fin q)))
    (s := fun a => a.elim s₀ fun a => a.elim s₁ s) (x := fun a => a.elim x₀ fun a => a.elim x₁ x)
    (v := fun a => a.elim d₀ fun a => a.elim ρ C') hu hη
    (by linarith : ((k : ℝ) + 4) * u ≤ 1 / 1024)
    (Option.rec hd₀ (Option.rec hρ hC)) (Option.rec hs₀ (Option.rec hs₁ hs))
    (by rwa [Fintype.sum_option, Fintype.sum_option]) (by omega) hM hy hr hR
    (by rwa [Fintype.sum_option, Fintype.sum_option]) le_rfl hM0 hdM (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (add_nonneg
        (mul_nonneg hu (abs_nonneg _)) hη)])
  rw [Fintype.sum_option, Fintype.sum_option] at key
  simp only [Option.elim] at key
  rw [add_sub_assoc] at key
  -- both raises
  obtain ⟨f1, f2⟩ := aux_first hu (by linarith) hη hm hd₁ hd₂ hM₃ he₃ hd₃
  have g := aux_second hu (by linarith) hη hm f1 f2 r1 r2 hd₄ ((add_le_add_iff_left d₀).1 key)
  -- the entries move the row by at most their errors
  have h1 : ∑ l, C' l * β l ≤ ∑ l, ((s l).leaves.map (x l)).sum * β l
      + ∑ l, |C' l - ((s l).leaves.map (x l)).sum| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h2 := (le_abs_self _).trans (abs_mul (C' l - ((s l).leaves.map (x l)).sum) (β l)).le
    have h3 := h2.trans (mul_le_of_le_one_right (abs_nonneg _) (hβ l))
    linarith
  have h2 := neg_abs_le (d₀ - (s₀.leaves.map x₀).sum)
  have h3 := neg_abs_le (ρ - (s₁.leaves.map x₁).sum)
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
